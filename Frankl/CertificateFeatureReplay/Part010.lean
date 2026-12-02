import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part010
import Frankl.CertificateFeatureReplay.Part008
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n320_0_0j0 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t0
private theorem n320_0_0j1 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t1
private theorem n320_0_0j2 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t2
private theorem n320_0_0j3 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t3
private theorem n320_0_0j5 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t5
private theorem n320_0_0j6 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n320_0_0v (fun _ => activeSpan0) n320_0_0t6
private theorem n320_0_0j7 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t7
private theorem n320_0_0j8 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t8
private theorem n320_0_0j9 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n320_0_0v (by simp) n320_0_0t9
private theorem n320_0_0j4 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue320_valid endpointValue321_valid endpointPass320_4
private theorem n320_0_0j10 : SpanFeatureComponent (atomOwner ⟨320,by decide⟩) 0 (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue320_valid endpointValue321_valid endpointPass320_10
theorem atomReplay320 : Numerics.SpanFeatureBounds (atomOwner ⟨320,by decide⟩) (atomSpan ⟨320,by decide⟩) (atomLeft ⟨320,by decide⟩) (atomRight ⟨320,by decide⟩) := by
  have hs : atomSpan ⟨320,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨320,by decide⟩ = (⟨3171373,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨320,by decide⟩ = (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n320_0_0j0
  · exact n320_0_0j1
  · exact n320_0_0j2
  · exact n320_0_0j3
  · exact n320_0_0j4
  · exact n320_0_0j5
  · exact n320_0_0j6
  · exact n320_0_0j7
  · exact n320_0_0j8
  · exact n320_0_0j9
  · exact n320_0_0j10
private theorem n321_0_0j0 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t0
private theorem n321_0_0j1 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t1
private theorem n321_0_0j2 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t2
private theorem n321_0_0j3 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t3
private theorem n321_0_0j5 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t5
private theorem n321_0_0j6 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n321_0_0v (fun _ => activeSpan0) n321_0_0t6
private theorem n321_0_0j7 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t7
private theorem n321_0_0j8 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t8
private theorem n321_0_0j9 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n321_0_0v (by simp) n321_0_0t9
private theorem n321_0_0j4 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue321_valid endpointValue322_valid endpointPass321_4
private theorem n321_0_0j10 : SpanFeatureComponent (atomOwner ⟨321,by decide⟩) 0 (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue321_valid endpointValue322_valid endpointPass321_10
theorem atomReplay321 : Numerics.SpanFeatureBounds (atomOwner ⟨321,by decide⟩) (atomSpan ⟨321,by decide⟩) (atomLeft ⟨321,by decide⟩) (atomRight ⟨321,by decide⟩) := by
  have hs : atomSpan ⟨321,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨321,by decide⟩ = (⟨2151443,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨321,by decide⟩ = (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n321_0_0j0
  · exact n321_0_0j1
  · exact n321_0_0j2
  · exact n321_0_0j3
  · exact n321_0_0j4
  · exact n321_0_0j5
  · exact n321_0_0j6
  · exact n321_0_0j7
  · exact n321_0_0j8
  · exact n321_0_0j9
  · exact n321_0_0j10
private theorem n322_0_0j0 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t0
private theorem n322_0_0j1 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t1
private theorem n322_0_0j2 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t2
private theorem n322_0_0j3 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t3
private theorem n322_0_0j5 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t5
private theorem n322_0_0j6 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n322_0_0v (fun _ => activeSpan0) n322_0_0t6
private theorem n322_0_0j7 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t7
private theorem n322_0_0j8 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t8
private theorem n322_0_0j9 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n322_0_0v (by simp) n322_0_0t9
private theorem n322_0_0j4 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue322_valid endpointValue323_valid endpointPass322_4
private theorem n322_0_0j10 : SpanFeatureComponent (atomOwner ⟨322,by decide⟩) 0 (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) (⟨50301,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue322_valid endpointValue323_valid endpointPass322_10
theorem atomReplay322 : Numerics.SpanFeatureBounds (atomOwner ⟨322,by decide⟩) (atomSpan ⟨322,by decide⟩) (atomLeft ⟨322,by decide⟩) (atomRight ⟨322,by decide⟩) := by
  have hs : atomSpan ⟨322,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨322,by decide⟩ = (⟨86488741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨322,by decide⟩ = (⟨50301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n322_0_0j0
  · exact n322_0_0j1
  · exact n322_0_0j2
  · exact n322_0_0j3
  · exact n322_0_0j4
  · exact n322_0_0j5
  · exact n322_0_0j6
  · exact n322_0_0j7
  · exact n322_0_0j8
  · exact n322_0_0j9
  · exact n322_0_0j10
private theorem n323_0_0j0 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t0
private theorem n323_0_0j1 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t1
private theorem n323_0_0j2 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t2
private theorem n323_0_0j3 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t3
private theorem n323_0_0j5 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t5
private theorem n323_0_0j6 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n323_0_0v (fun _ => activeSpan0) n323_0_0t6
private theorem n323_0_0j7 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t7
private theorem n323_0_0j8 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t8
private theorem n323_0_0j9 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n323_0_0v (by simp) n323_0_0t9
private theorem n323_0_0j4 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue323_valid endpointValue324_valid endpointPass323_4
private theorem n323_0_0j10 : SpanFeatureComponent (atomOwner ⟨323,by decide⟩) 0 (⟨50301,26214400,by decide,by decide⟩ : ℚ) (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue323_valid endpointValue324_valid endpointPass323_10
theorem atomReplay323 : Numerics.SpanFeatureBounds (atomOwner ⟨323,by decide⟩) (atomSpan ⟨323,by decide⟩) (atomLeft ⟨323,by decide⟩) (atomRight ⟨323,by decide⟩) := by
  have hs : atomSpan ⟨323,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨323,by decide⟩ = (⟨50301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨323,by decide⟩ = (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n323_0_0j0
  · exact n323_0_0j1
  · exact n323_0_0j2
  · exact n323_0_0j3
  · exact n323_0_0j4
  · exact n323_0_0j5
  · exact n323_0_0j6
  · exact n323_0_0j7
  · exact n323_0_0j8
  · exact n323_0_0j9
  · exact n323_0_0j10
private theorem n324_0_0j0 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t0
private theorem n324_0_0j1 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t1
private theorem n324_0_0j2 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t2
private theorem n324_0_0j3 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t3
private theorem n324_0_0j5 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t5
private theorem n324_0_0j6 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n324_0_0v (fun _ => activeSpan0) n324_0_0t6
private theorem n324_0_0j7 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t7
private theorem n324_0_0j8 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t8
private theorem n324_0_0j9 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n324_0_0v (by simp) n324_0_0t9
private theorem n324_0_0j4 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue324_valid endpointValue325_valid endpointPass324_4
private theorem n324_0_0j10 : SpanFeatureComponent (atomOwner ⟨324,by decide⟩) 0 (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue324_valid endpointValue325_valid endpointPass324_10
theorem atomReplay324 : Numerics.SpanFeatureBounds (atomOwner ⟨324,by decide⟩) (atomSpan ⟨324,by decide⟩) (atomLeft ⟨324,by decide⟩) (atomRight ⟨324,by decide⟩) := by
  have hs : atomSpan ⟨324,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨324,by decide⟩ = (⟨3494075,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨324,by decide⟩ = (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n324_0_0j0
  · exact n324_0_0j1
  · exact n324_0_0j2
  · exact n324_0_0j3
  · exact n324_0_0j4
  · exact n324_0_0j5
  · exact n324_0_0j6
  · exact n324_0_0j7
  · exact n324_0_0j8
  · exact n324_0_0j9
  · exact n324_0_0j10
private theorem n325_0_0j0 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t0
private theorem n325_0_0j1 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t1
private theorem n325_0_0j2 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t2
private theorem n325_0_0j3 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t3
private theorem n325_0_0j5 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t5
private theorem n325_0_0j6 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n325_0_0v (fun _ => activeSpan0) n325_0_0t6
private theorem n325_0_0j7 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t7
private theorem n325_0_0j8 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t8
private theorem n325_0_0j9 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n325_0_0v (by simp) n325_0_0t9
private theorem n325_0_0j4 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue325_valid endpointValue326_valid endpointPass325_4
private theorem n325_0_0j10 : SpanFeatureComponent (atomOwner ⟨325,by decide⟩) 0 (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) (⟨130691,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue325_valid endpointValue326_valid endpointPass325_10
theorem atomReplay325 : Numerics.SpanFeatureBounds (atomOwner ⟨325,by decide⟩) (atomSpan ⟨325,by decide⟩) (atomLeft ⟨325,by decide⟩) (atomRight ⟨325,by decide⟩) := by
  have hs : atomSpan ⟨325,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨325,by decide⟩ = (⟨10972997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨325,by decide⟩ = (⟨130691,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n325_0_0j0
  · exact n325_0_0j1
  · exact n325_0_0j2
  · exact n325_0_0j3
  · exact n325_0_0j4
  · exact n325_0_0j5
  · exact n325_0_0j6
  · exact n325_0_0j7
  · exact n325_0_0j8
  · exact n325_0_0j9
  · exact n325_0_0j10
private theorem n326_0_0j0 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t0
private theorem n326_0_0j1 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t1
private theorem n326_0_0j2 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t2
private theorem n326_0_0j3 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t3
private theorem n326_0_0j5 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t5
private theorem n326_0_0j6 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n326_0_0v (fun _ => activeSpan0) n326_0_0t6
private theorem n326_0_0j7 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t7
private theorem n326_0_0j8 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t8
private theorem n326_0_0j9 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n326_0_0v (by simp) n326_0_0t9
private theorem n326_0_0j4 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue326_valid endpointValue327_valid endpointPass326_4
private theorem n326_0_0j10 : SpanFeatureComponent (atomOwner ⟨326,by decide⟩) 0 (⟨130691,67108864,by decide,by decide⟩ : ℚ) (⟨173143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue326_valid endpointValue327_valid endpointPass326_10
theorem atomReplay326 : Numerics.SpanFeatureBounds (atomOwner ⟨326,by decide⟩) (atomSpan ⟨326,by decide⟩) (atomLeft ⟨326,by decide⟩) (atomRight ⟨326,by decide⟩) := by
  have hs : atomSpan ⟨326,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨326,by decide⟩ = (⟨130691,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨326,by decide⟩ = (⟨173143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n326_0_0j0
  · exact n326_0_0j1
  · exact n326_0_0j2
  · exact n326_0_0j3
  · exact n326_0_0j4
  · exact n326_0_0j5
  · exact n326_0_0j6
  · exact n326_0_0j7
  · exact n326_0_0j8
  · exact n326_0_0j9
  · exact n326_0_0j10
private theorem n327_0_0j0 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t0
private theorem n327_0_0j1 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t1
private theorem n327_0_0j2 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t2
private theorem n327_0_0j3 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t3
private theorem n327_0_0j5 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t5
private theorem n327_0_0j6 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n327_0_0v (fun _ => activeSpan0) n327_0_0t6
private theorem n327_0_0j7 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t7
private theorem n327_0_0j8 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t8
private theorem n327_0_0j9 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n327_0_0v (by simp) n327_0_0t9
private theorem n327_0_0j4 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue327_valid endpointValue328_valid endpointPass327_4
private theorem n327_0_0j10 : SpanFeatureComponent (atomOwner ⟨327,by decide⟩) 0 (⟨173143,88473600,by decide,by decide⟩ : ℚ) (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue327_valid endpointValue328_valid endpointPass327_10
theorem atomReplay327 : Numerics.SpanFeatureBounds (atomOwner ⟨327,by decide⟩) (atomSpan ⟨327,by decide⟩) (atomLeft ⟨327,by decide⟩) (atomRight ⟨327,by decide⟩) := by
  have hs : atomSpan ⟨327,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨327,by decide⟩ = (⟨173143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨327,by decide⟩ = (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n327_0_0j0
  · exact n327_0_0j1
  · exact n327_0_0j2
  · exact n327_0_0j3
  · exact n327_0_0j4
  · exact n327_0_0j5
  · exact n327_0_0j6
  · exact n327_0_0j7
  · exact n327_0_0j8
  · exact n327_0_0j9
  · exact n327_0_0j10
private theorem n328_0_0j0 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t0
private theorem n328_0_0j1 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t1
private theorem n328_0_0j2 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t2
private theorem n328_0_0j3 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t3
private theorem n328_0_0j5 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t5
private theorem n328_0_0j6 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n328_0_0v (fun _ => activeSpan0) n328_0_0t6
private theorem n328_0_0j7 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t7
private theorem n328_0_0j8 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t8
private theorem n328_0_0j9 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n328_0_0v (by simp) n328_0_0t9
private theorem n328_0_0j4 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue328_valid endpointValue329_valid endpointPass328_4
private theorem n328_0_0j10 : SpanFeatureComponent (atomOwner ⟨328,by decide⟩) 0 (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) (⟨16577,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue328_valid endpointValue329_valid endpointPass328_10
theorem atomReplay328 : Numerics.SpanFeatureBounds (atomOwner ⟨328,by decide⟩) (atomSpan ⟨328,by decide⟩) (atomLeft ⟨328,by decide⟩) (atomRight ⟨328,by decide⟩) := by
  have hs : atomSpan ⟨328,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨328,by decide⟩ = (⟨89082343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨328,by decide⟩ = (⟨16577,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n328_0_0j0
  · exact n328_0_0j1
  · exact n328_0_0j2
  · exact n328_0_0j3
  · exact n328_0_0j4
  · exact n328_0_0j5
  · exact n328_0_0j6
  · exact n328_0_0j7
  · exact n328_0_0j8
  · exact n328_0_0j9
  · exact n328_0_0j10
private theorem n329_0_0j0 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t0
private theorem n329_0_0j1 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t1
private theorem n329_0_0j2 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t2
private theorem n329_0_0j3 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t3
private theorem n329_0_0j5 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t5
private theorem n329_0_0j6 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n329_0_0v (fun _ => activeSpan0) n329_0_0t6
private theorem n329_0_0j7 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t7
private theorem n329_0_0j8 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t8
private theorem n329_0_0j9 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n329_0_0v (by simp) n329_0_0t9
private theorem n329_0_0j4 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue329_valid endpointValue330_valid endpointPass329_4
private theorem n329_0_0j10 : SpanFeatureComponent (atomOwner ⟨329,by decide⟩) 0 (⟨16577,8388608,by decide,by decide⟩ : ℚ) (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue329_valid endpointValue330_valid endpointPass329_10
theorem atomReplay329 : Numerics.SpanFeatureBounds (atomOwner ⟨329,by decide⟩) (atomSpan ⟨329,by decide⟩) (atomLeft ⟨329,by decide⟩) (atomRight ⟨329,by decide⟩) := by
  have hs : atomSpan ⟨329,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨329,by decide⟩ = (⟨16577,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨329,by decide⟩ = (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n329_0_0j0
  · exact n329_0_0j1
  · exact n329_0_0j2
  · exact n329_0_0j3
  · exact n329_0_0j4
  · exact n329_0_0j5
  · exact n329_0_0j6
  · exact n329_0_0j7
  · exact n329_0_0j8
  · exact n329_0_0j9
  · exact n329_0_0j10
private theorem n330_0_0j0 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t0
private theorem n330_0_0j1 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t1
private theorem n330_0_0j2 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t2
private theorem n330_0_0j3 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t3
private theorem n330_0_0j5 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t5
private theorem n330_0_0j6 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n330_0_0v (fun _ => activeSpan0) n330_0_0t6
private theorem n330_0_0j7 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t7
private theorem n330_0_0j8 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t8
private theorem n330_0_0j9 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n330_0_0v (by simp) n330_0_0t9
private theorem n330_0_0j4 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue330_valid endpointValue331_valid endpointPass330_4
private theorem n330_0_0j10 : SpanFeatureComponent (atomOwner ⟨330,by decide⟩) 0 (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) (⟨282449,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue330_valid endpointValue331_valid endpointPass330_10
theorem atomReplay330 : Numerics.SpanFeatureBounds (atomOwner ⟨330,by decide⟩) (atomSpan ⟨330,by decide⟩) (atomLeft ⟨330,by decide⟩) (atomRight ⟨330,by decide⟩) := by
  have hs : atomSpan ⟨330,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨330,by decide⟩ = (⟨89949581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨330,by decide⟩ = (⟨282449,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n330_0_0j0
  · exact n330_0_0j1
  · exact n330_0_0j2
  · exact n330_0_0j3
  · exact n330_0_0j4
  · exact n330_0_0j5
  · exact n330_0_0j6
  · exact n330_0_0j7
  · exact n330_0_0j8
  · exact n330_0_0j9
  · exact n330_0_0j10
private theorem n331_0_0j0 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t0
private theorem n331_0_0j1 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t1
private theorem n331_0_0j2 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t2
private theorem n331_0_0j3 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t3
private theorem n331_0_0j5 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t5
private theorem n331_0_0j6 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n331_0_0v (fun _ => activeSpan0) n331_0_0t6
private theorem n331_0_0j7 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t7
private theorem n331_0_0j8 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t8
private theorem n331_0_0j9 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n331_0_0v (by simp) n331_0_0t9
private theorem n331_0_0j4 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue331_valid endpointValue332_valid endpointPass331_4
private theorem n331_0_0j10 : SpanFeatureComponent (atomOwner ⟨331,by decide⟩) 0 (⟨282449,141557760,by decide,by decide⟩ : ℚ) (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue331_valid endpointValue332_valid endpointPass331_10
theorem atomReplay331 : Numerics.SpanFeatureBounds (atomOwner ⟨331,by decide⟩) (atomSpan ⟨331,by decide⟩) (atomLeft ⟨331,by decide⟩) (atomRight ⟨331,by decide⟩) := by
  have hs : atomSpan ⟨331,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨331,by decide⟩ = (⟨282449,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨331,by decide⟩ = (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n331_0_0j0
  · exact n331_0_0j1
  · exact n331_0_0j2
  · exact n331_0_0j3
  · exact n331_0_0j4
  · exact n331_0_0j5
  · exact n331_0_0j6
  · exact n331_0_0j7
  · exact n331_0_0j8
  · exact n331_0_0j9
  · exact n331_0_0j10
private theorem n332_0_0j0 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t0
private theorem n332_0_0j1 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t1
private theorem n332_0_0j2 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t2
private theorem n332_0_0j3 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t3
private theorem n332_0_0j5 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t5
private theorem n332_0_0j6 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n332_0_0v (fun _ => activeSpan0) n332_0_0t6
private theorem n332_0_0j7 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t7
private theorem n332_0_0j8 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t8
private theorem n332_0_0j9 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n332_0_0v (by simp) n332_0_0t9
private theorem n332_0_0j4 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue332_valid endpointValue333_valid endpointPass332_4
private theorem n332_0_0j10 : SpanFeatureComponent (atomOwner ⟨332,by decide⟩) 0 (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue332_valid endpointValue333_valid endpointPass332_10
theorem atomReplay332 : Numerics.SpanFeatureBounds (atomOwner ⟨332,by decide⟩) (atomSpan ⟨332,by decide⟩) (atomLeft ⟨332,by decide⟩) (atomRight ⟨332,by decide⟩) := by
  have hs : atomSpan ⟨332,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨332,by decide⟩ = (⟨3363633,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨332,by decide⟩ = (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n332_0_0j0
  · exact n332_0_0j1
  · exact n332_0_0j2
  · exact n332_0_0j3
  · exact n332_0_0j4
  · exact n332_0_0j5
  · exact n332_0_0j6
  · exact n332_0_0j7
  · exact n332_0_0j8
  · exact n332_0_0j9
  · exact n332_0_0j10
private theorem n333_0_0j0 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t0
private theorem n333_0_0j1 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t1
private theorem n333_0_0j2 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t2
private theorem n333_0_0j3 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t3
private theorem n333_0_0j5 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t5
private theorem n333_0_0j6 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n333_0_0v (fun _ => activeSpan0) n333_0_0t6
private theorem n333_0_0j7 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t7
private theorem n333_0_0j8 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t8
private theorem n333_0_0j9 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n333_0_0v (by simp) n333_0_0t9
private theorem n333_0_0j4 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue333_valid endpointValue334_valid endpointPass333_4
private theorem n333_0_0j10 : SpanFeatureComponent (atomOwner ⟨333,by decide⟩) 0 (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue333_valid endpointValue334_valid endpointPass333_10
theorem atomReplay333 : Numerics.SpanFeatureBounds (atomOwner ⟨333,by decide⟩) (atomSpan ⟨333,by decide⟩) (atomLeft ⟨333,by decide⟩) (atomRight ⟨333,by decide⟩) := by
  have hs : atomSpan ⟨333,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨333,by decide⟩ = (⟨11406601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨333,by decide⟩ = (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n333_0_0j0
  · exact n333_0_0j1
  · exact n333_0_0j2
  · exact n333_0_0j3
  · exact n333_0_0j4
  · exact n333_0_0j5
  · exact n333_0_0j6
  · exact n333_0_0j7
  · exact n333_0_0j8
  · exact n333_0_0j9
  · exact n333_0_0j10
private theorem n334_0_0j0 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t0
private theorem n334_0_0j1 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t1
private theorem n334_0_0j2 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t2
private theorem n334_0_0j3 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t3
private theorem n334_0_0j5 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t5
private theorem n334_0_0j6 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n334_0_0v (fun _ => activeSpan0) n334_0_0t6
private theorem n334_0_0j7 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t7
private theorem n334_0_0j8 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t8
private theorem n334_0_0j9 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n334_0_0v (by simp) n334_0_0t9
private theorem n334_0_0j4 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue334_valid endpointValue335_valid endpointPass334_4
private theorem n334_0_0j10 : SpanFeatureComponent (atomOwner ⟨334,by decide⟩) 0 (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) (⟨833,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue334_valid endpointValue335_valid endpointPass334_10
theorem atomReplay334 : Numerics.SpanFeatureBounds (atomOwner ⟨334,by decide⟩) (atomSpan ⟨334,by decide⟩) (atomLeft ⟨334,by decide⟩) (atomRight ⟨334,by decide⟩) := by
  have hs : atomSpan ⟨334,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨334,by decide⟩ = (⟨3667513,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨334,by decide⟩ = (⟨833,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n334_0_0j0
  · exact n334_0_0j1
  · exact n334_0_0j2
  · exact n334_0_0j3
  · exact n334_0_0j4
  · exact n334_0_0j5
  · exact n334_0_0j6
  · exact n334_0_0j7
  · exact n334_0_0j8
  · exact n334_0_0j9
  · exact n334_0_0j10
private theorem n335_0_0j0 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t0
private theorem n335_0_0j1 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t1
private theorem n335_0_0j2 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t2
private theorem n335_0_0j3 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t3
private theorem n335_0_0j5 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t5
private theorem n335_0_0j6 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n335_0_0v (fun _ => activeSpan0) n335_0_0t6
private theorem n335_0_0j7 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t7
private theorem n335_0_0j8 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t8
private theorem n335_0_0j9 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n335_0_0v (by simp) n335_0_0t9
private theorem n335_0_0j4 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue335_valid endpointValue336_valid endpointPass335_4
private theorem n335_0_0j10 : SpanFeatureComponent (atomOwner ⟨335,by decide⟩) 0 (⟨833,409600,by decide,by decide⟩ : ℚ) (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue335_valid endpointValue336_valid endpointPass335_10
theorem atomReplay335 : Numerics.SpanFeatureBounds (atomOwner ⟨335,by decide⟩) (atomSpan ⟨335,by decide⟩) (atomLeft ⟨335,by decide⟩) (atomRight ⟨335,by decide⟩) := by
  have hs : atomSpan ⟨335,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨335,by decide⟩ = (⟨833,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨335,by decide⟩ = (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n335_0_0j0
  · exact n335_0_0j1
  · exact n335_0_0j2
  · exact n335_0_0j3
  · exact n335_0_0j4
  · exact n335_0_0j5
  · exact n335_0_0j6
  · exact n335_0_0j7
  · exact n335_0_0j8
  · exact n335_0_0j9
  · exact n335_0_0j10
private theorem n336_0_0j0 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t0
private theorem n336_0_0j1 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t1
private theorem n336_0_0j2 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t2
private theorem n336_0_0j3 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t3
private theorem n336_0_0j5 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t5
private theorem n336_0_0j6 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n336_0_0v (fun _ => activeSpan0) n336_0_0t6
private theorem n336_0_0j7 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t7
private theorem n336_0_0j8 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t8
private theorem n336_0_0j9 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n336_0_0v (by simp) n336_0_0t9
private theorem n336_0_0j4 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue336_valid endpointValue337_valid endpointPass336_4
private theorem n336_0_0j10 : SpanFeatureComponent (atomOwner ⟨336,by decide⟩) 0 (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue336_valid endpointValue337_valid endpointPass336_10
theorem atomReplay336 : Numerics.SpanFeatureBounds (atomOwner ⟨336,by decide⟩) (atomSpan ⟨336,by decide⟩) (atomLeft ⟨336,by decide⟩) (atomRight ⟨336,by decide⟩) := by
  have hs : atomSpan ⟨336,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨336,by decide⟩ = (⟨18511747,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨336,by decide⟩ = (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n336_0_0j0
  · exact n336_0_0j1
  · exact n336_0_0j2
  · exact n336_0_0j3
  · exact n336_0_0j4
  · exact n336_0_0j5
  · exact n336_0_0j6
  · exact n336_0_0j7
  · exact n336_0_0j8
  · exact n336_0_0j9
  · exact n336_0_0j10
private theorem n337_0_0j0 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t0
private theorem n337_0_0j1 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t1
private theorem n337_0_0j2 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t2
private theorem n337_0_0j3 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t3
private theorem n337_0_0j5 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t5
private theorem n337_0_0j6 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n337_0_0v (fun _ => activeSpan0) n337_0_0t6
private theorem n337_0_0j7 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t7
private theorem n337_0_0j8 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t8
private theorem n337_0_0j9 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n337_0_0v (by simp) n337_0_0t9
private theorem n337_0_0j4 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue337_valid endpointValue338_valid endpointPass337_4
private theorem n337_0_0j10 : SpanFeatureComponent (atomOwner ⟨337,by decide⟩) 0 (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue337_valid endpointValue338_valid endpointPass337_10
theorem atomReplay337 : Numerics.SpanFeatureBounds (atomOwner ⟨337,by decide⟩) (atomSpan ⟨337,by decide⟩) (atomLeft ⟨337,by decide⟩) (atomRight ⟨337,by decide⟩) := by
  have hs : atomSpan ⟨337,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨337,by decide⟩ = (⟨11624327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨337,by decide⟩ = (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n337_0_0j0
  · exact n337_0_0j1
  · exact n337_0_0j2
  · exact n337_0_0j3
  · exact n337_0_0j4
  · exact n337_0_0j5
  · exact n337_0_0j6
  · exact n337_0_0j7
  · exact n337_0_0j8
  · exact n337_0_0j9
  · exact n337_0_0j10
private theorem n338_0_0j0 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t0
private theorem n338_0_0j1 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t1
private theorem n338_0_0j2 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t2
private theorem n338_0_0j3 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t3
private theorem n338_0_0j5 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t5
private theorem n338_0_0j6 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n338_0_0v (fun _ => activeSpan0) n338_0_0t6
private theorem n338_0_0j7 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t7
private theorem n338_0_0j8 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t8
private theorem n338_0_0j9 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n338_0_0v (by simp) n338_0_0t9
private theorem n338_0_0j4 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue338_valid endpointValue339_valid endpointPass338_4
private theorem n338_0_0j10 : SpanFeatureComponent (atomOwner ⟨338,by decide⟩) 0 (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) (⟨58667,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue338_valid endpointValue339_valid endpointPass338_10
theorem atomReplay338 : Numerics.SpanFeatureBounds (atomOwner ⟨338,by decide⟩) (atomSpan ⟨338,by decide⟩) (atomLeft ⟨338,by decide⟩) (atomRight ⟨338,by decide⟩) := by
  have hs : atomSpan ⟨338,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨338,by decide⟩ = (⟨3460399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨338,by decide⟩ = (⟨58667,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n338_0_0j0
  · exact n338_0_0j1
  · exact n338_0_0j2
  · exact n338_0_0j3
  · exact n338_0_0j4
  · exact n338_0_0j5
  · exact n338_0_0j6
  · exact n338_0_0j7
  · exact n338_0_0j8
  · exact n338_0_0j9
  · exact n338_0_0j10
private theorem n339_0_0j0 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t0
private theorem n339_0_0j1 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t1
private theorem n339_0_0j2 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t2
private theorem n339_0_0j3 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t3
private theorem n339_0_0j5 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t5
private theorem n339_0_0j6 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n339_0_0v (fun _ => activeSpan0) n339_0_0t6
private theorem n339_0_0j7 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t7
private theorem n339_0_0j8 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t8
private theorem n339_0_0j9 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n339_0_0v (by simp) n339_0_0t9
private theorem n339_0_0j4 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue339_valid endpointValue340_valid endpointPass339_4
private theorem n339_0_0j10 : SpanFeatureComponent (atomOwner ⟨339,by decide⟩) 0 (⟨58667,28311552,by decide,by decide⟩ : ℚ) (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue339_valid endpointValue340_valid endpointPass339_10
theorem atomReplay339 : Numerics.SpanFeatureBounds (atomOwner ⟨339,by decide⟩) (atomSpan ⟨339,by decide⟩) (atomLeft ⟨339,by decide⟩) (atomRight ⟨339,by decide⟩) := by
  have hs : atomSpan ⟨339,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨339,by decide⟩ = (⟨58667,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨339,by decide⟩ = (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n339_0_0j0
  · exact n339_0_0j1
  · exact n339_0_0j2
  · exact n339_0_0j3
  · exact n339_0_0j4
  · exact n339_0_0j5
  · exact n339_0_0j6
  · exact n339_0_0j7
  · exact n339_0_0j8
  · exact n339_0_0j9
  · exact n339_0_0j10
private theorem n340_0_0j0 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t0
private theorem n340_0_0j1 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t1
private theorem n340_0_0j2 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t2
private theorem n340_0_0j3 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t3
private theorem n340_0_0j5 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t5
private theorem n340_0_0j6 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n340_0_0v (fun _ => activeSpan0) n340_0_0t6
private theorem n340_0_0j7 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t7
private theorem n340_0_0j8 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t8
private theorem n340_0_0j9 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n340_0_0v (by simp) n340_0_0t9
private theorem n340_0_0j4 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue340_valid endpointValue341_valid endpointPass340_4
private theorem n340_0_0j10 : SpanFeatureComponent (atomOwner ⟨340,by decide⟩) 0 (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) (⟨87723,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue340_valid endpointValue341_valid endpointPass340_10
theorem atomReplay340 : Numerics.SpanFeatureBounds (atomOwner ⟨340,by decide⟩) (atomSpan ⟨340,by decide⟩) (atomLeft ⟨340,by decide⟩) (atomRight ⟨340,by decide⟩) := by
  have hs : atomSpan ⟨340,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨340,by decide⟩ = (⟨94303891,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨340,by decide⟩ = (⟨87723,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n340_0_0j0
  · exact n340_0_0j1
  · exact n340_0_0j2
  · exact n340_0_0j3
  · exact n340_0_0j4
  · exact n340_0_0j5
  · exact n340_0_0j6
  · exact n340_0_0j7
  · exact n340_0_0j8
  · exact n340_0_0j9
  · exact n340_0_0j10
private theorem n341_0_0j0 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t0
private theorem n341_0_0j1 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t1
private theorem n341_0_0j2 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t2
private theorem n341_0_0j3 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t3
private theorem n341_0_0j5 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t5
private theorem n341_0_0j6 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n341_0_0v (fun _ => activeSpan0) n341_0_0t6
private theorem n341_0_0j7 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t7
private theorem n341_0_0j8 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t8
private theorem n341_0_0j9 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n341_0_0v (by simp) n341_0_0t9
private theorem n341_0_0j4 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue341_valid endpointValue342_valid endpointPass341_4
private theorem n341_0_0j10 : SpanFeatureComponent (atomOwner ⟨341,by decide⟩) 0 (⟨87723,41943040,by decide,by decide⟩ : ℚ) (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue341_valid endpointValue342_valid endpointPass341_10
theorem atomReplay341 : Numerics.SpanFeatureBounds (atomOwner ⟨341,by decide⟩) (atomSpan ⟨341,by decide⟩) (atomLeft ⟨341,by decide⟩) (atomRight ⟨341,by decide⟩) := by
  have hs : atomSpan ⟨341,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨341,by decide⟩ = (⟨87723,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨341,by decide⟩ = (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n341_0_0j0
  · exact n341_0_0j1
  · exact n341_0_0j2
  · exact n341_0_0j3
  · exact n341_0_0j4
  · exact n341_0_0j5
  · exact n341_0_0j6
  · exact n341_0_0j7
  · exact n341_0_0j8
  · exact n341_0_0j9
  · exact n341_0_0j10
private theorem n342_0_0j0 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t0
private theorem n342_0_0j1 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t1
private theorem n342_0_0j2 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t2
private theorem n342_0_0j3 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t3
private theorem n342_0_0j5 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t5
private theorem n342_0_0j6 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n342_0_0v (fun _ => activeSpan0) n342_0_0t6
private theorem n342_0_0j7 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t7
private theorem n342_0_0j8 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t8
private theorem n342_0_0j9 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n342_0_0v (by simp) n342_0_0t9
private theorem n342_0_0j4 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue342_valid endpointValue343_valid endpointPass342_4
private theorem n342_0_0j10 : SpanFeatureComponent (atomOwner ⟨342,by decide⟩) 0 (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) (⟨186749,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue342_valid endpointValue343_valid endpointPass342_10
theorem atomReplay342 : Numerics.SpanFeatureBounds (atomOwner ⟨342,by decide⟩) (atomSpan ⟨342,by decide⟩) (atomLeft ⟨342,by decide⟩) (atomRight ⟨342,by decide⟩) := by
  have hs : atomSpan ⟨342,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨342,by decide⟩ = (⟨95178041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨342,by decide⟩ = (⟨186749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n342_0_0j0
  · exact n342_0_0j1
  · exact n342_0_0j2
  · exact n342_0_0j3
  · exact n342_0_0j4
  · exact n342_0_0j5
  · exact n342_0_0j6
  · exact n342_0_0j7
  · exact n342_0_0j8
  · exact n342_0_0j9
  · exact n342_0_0j10
private theorem n343_0_0j0 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t0
private theorem n343_0_0j1 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t1
private theorem n343_0_0j2 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t2
private theorem n343_0_0j3 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t3
private theorem n343_0_0j5 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t5
private theorem n343_0_0j6 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n343_0_0v (fun _ => activeSpan0) n343_0_0t6
private theorem n343_0_0j7 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t7
private theorem n343_0_0j8 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t8
private theorem n343_0_0j9 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n343_0_0v (by simp) n343_0_0t9
private theorem n343_0_0j4 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue343_valid endpointValue344_valid endpointPass343_4
private theorem n343_0_0j10 : SpanFeatureComponent (atomOwner ⟨343,by decide⟩) 0 (⟨186749,88473600,by decide,by decide⟩ : ℚ) (⟨142301,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue343_valid endpointValue344_valid endpointPass343_10
theorem atomReplay343 : Numerics.SpanFeatureBounds (atomOwner ⟨343,by decide⟩) (atomSpan ⟨343,by decide⟩) (atomLeft ⟨343,by decide⟩) (atomRight ⟨343,by decide⟩) := by
  have hs : atomSpan ⟨343,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨343,by decide⟩ = (⟨186749,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨343,by decide⟩ = (⟨142301,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n343_0_0j0
  · exact n343_0_0j1
  · exact n343_0_0j2
  · exact n343_0_0j3
  · exact n343_0_0j4
  · exact n343_0_0j5
  · exact n343_0_0j6
  · exact n343_0_0j7
  · exact n343_0_0j8
  · exact n343_0_0j9
  · exact n343_0_0j10
private theorem n344_0_0j0 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t0
private theorem n344_0_0j1 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t1
private theorem n344_0_0j2 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t2
private theorem n344_0_0j3 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t3
private theorem n344_0_0j5 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t5
private theorem n344_0_0j6 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n344_0_0v (fun _ => activeSpan0) n344_0_0t6
private theorem n344_0_0j7 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t7
private theorem n344_0_0j8 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t8
private theorem n344_0_0j9 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n344_0_0v (by simp) n344_0_0t9
private theorem n344_0_0j4 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue344_valid endpointValue345_valid endpointPass344_4
private theorem n344_0_0j10 : SpanFeatureComponent (atomOwner ⟨344,by decide⟩) 0 (⟨142301,67108864,by decide,by decide⟩ : ℚ) (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue344_valid endpointValue345_valid endpointPass344_10
theorem atomReplay344 : Numerics.SpanFeatureBounds (atomOwner ⟨344,by decide⟩) (atomSpan ⟨344,by decide⟩) (atomLeft ⟨344,by decide⟩) (atomRight ⟨344,by decide⟩) := by
  have hs : atomSpan ⟨344,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨344,by decide⟩ = (⟨142301,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨344,by decide⟩ = (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n344_0_0j0
  · exact n344_0_0j1
  · exact n344_0_0j2
  · exact n344_0_0j3
  · exact n344_0_0j4
  · exact n344_0_0j5
  · exact n344_0_0j6
  · exact n344_0_0j7
  · exact n344_0_0j8
  · exact n344_0_0j9
  · exact n344_0_0j10
private theorem n345_0_0j0 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t0
private theorem n345_0_0j1 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t1
private theorem n345_0_0j2 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t2
private theorem n345_0_0j3 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t3
private theorem n345_0_0j5 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t5
private theorem n345_0_0j6 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n345_0_0v (fun _ => activeSpan0) n345_0_0t6
private theorem n345_0_0j7 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t7
private theorem n345_0_0j8 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t8
private theorem n345_0_0j9 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n345_0_0v (by simp) n345_0_0t9
private theorem n345_0_0j4 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue345_valid endpointValue346_valid endpointPass345_4
private theorem n345_0_0j10 : SpanFeatureComponent (atomOwner ⟨345,by decide⟩) 0 (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue345_valid endpointValue346_valid endpointPass345_10
theorem atomReplay345 : Numerics.SpanFeatureBounds (atomOwner ⟨345,by decide⟩) (atomSpan ⟨345,by decide⟩) (atomLeft ⟨345,by decide⟩) (atomRight ⟨345,by decide⟩) := by
  have hs : atomSpan ⟨345,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨345,by decide⟩ = (⟨12061387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨345,by decide⟩ = (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n345_0_0j0
  · exact n345_0_0j1
  · exact n345_0_0j2
  · exact n345_0_0j3
  · exact n345_0_0j4
  · exact n345_0_0j5
  · exact n345_0_0j6
  · exact n345_0_0j7
  · exact n345_0_0j8
  · exact n345_0_0j9
  · exact n345_0_0j10
private theorem n346_0_0j0 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t0
private theorem n346_0_0j1 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t1
private theorem n346_0_0j2 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t2
private theorem n346_0_0j3 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t3
private theorem n346_0_0j5 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t5
private theorem n346_0_0j6 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n346_0_0v (fun _ => activeSpan0) n346_0_0t6
private theorem n346_0_0j7 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t7
private theorem n346_0_0j8 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t8
private theorem n346_0_0j9 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n346_0_0v (by simp) n346_0_0t9
private theorem n346_0_0j4 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue346_valid endpointValue347_valid endpointPass346_4
private theorem n346_0_0j10 : SpanFeatureComponent (atomOwner ⟨346,by decide⟩) 0 (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) (⟨56347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue346_valid endpointValue347_valid endpointPass346_10
theorem atomReplay346 : Numerics.SpanFeatureBounds (atomOwner ⟨346,by decide⟩) (atomSpan ⟨346,by decide⟩) (atomLeft ⟨346,by decide⟩) (atomRight ⟨346,by decide⟩) := by
  have hs : atomSpan ⟨346,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨346,by decide⟩ = (⟨19385849,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨346,by decide⟩ = (⟨56347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n346_0_0j0
  · exact n346_0_0j1
  · exact n346_0_0j2
  · exact n346_0_0j3
  · exact n346_0_0j4
  · exact n346_0_0j5
  · exact n346_0_0j6
  · exact n346_0_0j7
  · exact n346_0_0j8
  · exact n346_0_0j9
  · exact n346_0_0j10
private theorem n347_0_0j0 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t0
private theorem n347_0_0j1 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t1
private theorem n347_0_0j2 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t2
private theorem n347_0_0j3 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t3
private theorem n347_0_0j5 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t5
private theorem n347_0_0j6 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n347_0_0v (fun _ => activeSpan0) n347_0_0t6
private theorem n347_0_0j7 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t7
private theorem n347_0_0j8 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t8
private theorem n347_0_0j9 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n347_0_0v (by simp) n347_0_0t9
private theorem n347_0_0j4 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue347_valid endpointValue348_valid endpointPass347_4
private theorem n347_0_0j10 : SpanFeatureComponent (atomOwner ⟨347,by decide⟩) 0 (⟨56347,26214400,by decide,by decide⟩ : ℚ) (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue347_valid endpointValue348_valid endpointPass347_10
theorem atomReplay347 : Numerics.SpanFeatureBounds (atomOwner ⟨347,by decide⟩) (atomSpan ⟨347,by decide⟩) (atomLeft ⟨347,by decide⟩) (atomRight ⟨347,by decide⟩) := by
  have hs : atomSpan ⟨347,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨347,by decide⟩ = (⟨56347,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨347,by decide⟩ = (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n347_0_0j0
  · exact n347_0_0j1
  · exact n347_0_0j2
  · exact n347_0_0j3
  · exact n347_0_0j4
  · exact n347_0_0j5
  · exact n347_0_0j6
  · exact n347_0_0j7
  · exact n347_0_0j8
  · exact n347_0_0j9
  · exact n347_0_0j10
private theorem n348_0_0j0 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t0
private theorem n348_0_0j1 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t1
private theorem n348_0_0j2 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t2
private theorem n348_0_0j3 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t3
private theorem n348_0_0j5 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t5
private theorem n348_0_0j6 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n348_0_0v (fun _ => activeSpan0) n348_0_0t6
private theorem n348_0_0j7 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t7
private theorem n348_0_0j8 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t8
private theorem n348_0_0j9 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n348_0_0v (by simp) n348_0_0t9
private theorem n348_0_0j4 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue348_valid endpointValue349_valid endpointPass348_4
private theorem n348_0_0j10 : SpanFeatureComponent (atomOwner ⟨348,by decide⟩) 0 (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) (⟨491225,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue348_valid endpointValue349_valid endpointPass348_10
theorem atomReplay348 : Numerics.SpanFeatureBounds (atomOwner ⟨348,by decide⟩) (atomSpan ⟨348,by decide⟩) (atomLeft ⟨348,by decide⟩) (atomRight ⟨348,by decide⟩) := by
  have hs : atomSpan ⟨348,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨348,by decide⟩ = (⟨97806203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨348,by decide⟩ = (⟨491225,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n348_0_0j0
  · exact n348_0_0j1
  · exact n348_0_0j2
  · exact n348_0_0j3
  · exact n348_0_0j4
  · exact n348_0_0j5
  · exact n348_0_0j6
  · exact n348_0_0j7
  · exact n348_0_0j8
  · exact n348_0_0j9
  · exact n348_0_0j10
private theorem n349_0_0j0 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t0
private theorem n349_0_0j1 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t1
private theorem n349_0_0j2 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t2
private theorem n349_0_0j3 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t3
private theorem n349_0_0j5 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t5
private theorem n349_0_0j6 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n349_0_0v (fun _ => activeSpan0) n349_0_0t6
private theorem n349_0_0j7 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t7
private theorem n349_0_0j8 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t8
private theorem n349_0_0j9 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n349_0_0v (by simp) n349_0_0t9
private theorem n349_0_0j4 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue349_valid endpointValue350_valid endpointPass349_4
private theorem n349_0_0j10 : SpanFeatureComponent (atomOwner ⟨349,by decide⟩) 0 (⟨491225,226492416,by decide,by decide⟩ : ℚ) (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue349_valid endpointValue350_valid endpointPass349_10
theorem atomReplay349 : Numerics.SpanFeatureBounds (atomOwner ⟨349,by decide⟩) (atomSpan ⟨349,by decide⟩) (atomLeft ⟨349,by decide⟩) (atomRight ⟨349,by decide⟩) := by
  have hs : atomSpan ⟨349,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨349,by decide⟩ = (⟨491225,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨349,by decide⟩ = (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n349_0_0j0
  · exact n349_0_0j1
  · exact n349_0_0j2
  · exact n349_0_0j3
  · exact n349_0_0j4
  · exact n349_0_0j5
  · exact n349_0_0j6
  · exact n349_0_0j7
  · exact n349_0_0j8
  · exact n349_0_0j9
  · exact n349_0_0j10
private theorem n350_0_0j0 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t0
private theorem n350_0_0j1 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t1
private theorem n350_0_0j2 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t2
private theorem n350_0_0j3 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t3
private theorem n350_0_0j5 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t5
private theorem n350_0_0j6 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n350_0_0v (fun _ => activeSpan0) n350_0_0t6
private theorem n350_0_0j7 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t7
private theorem n350_0_0j8 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t8
private theorem n350_0_0j9 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n350_0_0v (by simp) n350_0_0t9
private theorem n350_0_0j4 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue350_valid endpointValue351_valid endpointPass350_4
private theorem n350_0_0j10 : SpanFeatureComponent (atomOwner ⟨350,by decide⟩) 0 (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) (⟨121,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue350_valid endpointValue351_valid endpointPass350_10
theorem atomReplay350 : Numerics.SpanFeatureBounds (atomOwner ⟨350,by decide⟩) (atomSpan ⟨350,by decide⟩) (atomLeft ⟨350,by decide⟩) (atomRight ⟨350,by decide⟩) := by
  have hs : atomSpan ⟨350,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨350,by decide⟩ = (⟨3654963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨350,by decide⟩ = (⟨121,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n350_0_0j0
  · exact n350_0_0j1
  · exact n350_0_0j2
  · exact n350_0_0j3
  · exact n350_0_0j4
  · exact n350_0_0j5
  · exact n350_0_0j6
  · exact n350_0_0j7
  · exact n350_0_0j8
  · exact n350_0_0j9
  · exact n350_0_0j10
private theorem n351_0_0j0 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t0
private theorem n351_0_0j1 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t1
private theorem n351_0_0j2 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t2
private theorem n351_0_0j3 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t3
private theorem n351_0_0j5 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t5
private theorem n351_0_0j6 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n351_0_0v (fun _ => activeSpan0) n351_0_0t6
private theorem n351_0_0j7 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t7
private theorem n351_0_0j8 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t8
private theorem n351_0_0j9 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n351_0_0v (by simp) n351_0_0t9
private theorem n351_0_0j4 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion6.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue351_valid endpointValue352_valid endpointPass351_4
private theorem n351_0_0j10 : SpanFeatureComponent (atomOwner ⟨351,by decide⟩) 0 (⟨121,55296,by decide,by decide⟩ : ℚ) (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion227.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue351_valid endpointValue352_valid endpointPass351_10
theorem atomReplay351 : Numerics.SpanFeatureBounds (atomOwner ⟨351,by decide⟩) (atomSpan ⟨351,by decide⟩) (atomLeft ⟨351,by decide⟩) (atomRight ⟨351,by decide⟩) := by
  have hs : atomSpan ⟨351,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨351,by decide⟩ = (⟨121,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨351,by decide⟩ = (⟨99562591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n351_0_0j0
  · exact n351_0_0j1
  · exact n351_0_0j2
  · exact n351_0_0j3
  · exact n351_0_0j4
  · exact n351_0_0j5
  · exact n351_0_0j6
  · exact n351_0_0j7
  · exact n351_0_0j8
  · exact n351_0_0j9
  · exact n351_0_0j10

theorem replayPart10 : CoversIndices AtomReplayed 320 352 := by
  refine coversIndices_of_fin (P := AtomReplayed) 320 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay320
  · intro h
    exact atomReplay321
  · intro h
    exact atomReplay322
  · intro h
    exact atomReplay323
  · intro h
    exact atomReplay324
  · intro h
    exact atomReplay325
  · intro h
    exact atomReplay326
  · intro h
    exact atomReplay327
  · intro h
    exact atomReplay328
  · intro h
    exact atomReplay329
  · intro h
    exact atomReplay330
  · intro h
    exact atomReplay331
  · intro h
    exact atomReplay332
  · intro h
    exact atomReplay333
  · intro h
    exact atomReplay334
  · intro h
    exact atomReplay335
  · intro h
    exact atomReplay336
  · intro h
    exact atomReplay337
  · intro h
    exact atomReplay338
  · intro h
    exact atomReplay339
  · intro h
    exact atomReplay340
  · intro h
    exact atomReplay341
  · intro h
    exact atomReplay342
  · intro h
    exact atomReplay343
  · intro h
    exact atomReplay344
  · intro h
    exact atomReplay345
  · intro h
    exact atomReplay346
  · intro h
    exact atomReplay347
  · intro h
    exact atomReplay348
  · intro h
    exact atomReplay349
  · intro h
    exact atomReplay350
  · intro h
    exact atomReplay351
end Frankl.CertificateFeature
