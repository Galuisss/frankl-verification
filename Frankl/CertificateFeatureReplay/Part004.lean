import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part004
import Frankl.CertificateFeatureReplay.Part002
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n128_0_0j0 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t0
private theorem n128_0_0j1 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t1
private theorem n128_0_0j2 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t2
private theorem n128_0_0j3 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t3
private theorem n128_0_0j5 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t5
private theorem n128_0_0j6 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n128_0_0v (fun _ => activeSpan0) n128_0_0t6
private theorem n128_0_0j7 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t7
private theorem n128_0_0j8 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t8
private theorem n128_0_0j9 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n128_0_0v (by simp) n128_0_0t9
private theorem n128_0_0j4 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue128_valid endpointValue129_valid endpointPass128_4
private theorem n128_0_0j10 : SpanFeatureComponent (atomOwner ⟨128,by decide⟩) 0 (⟨630509,1677721600,by decide,by decide⟩ : ℚ) (⟨86359,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue128_valid endpointValue129_valid endpointPass128_10
theorem atomReplay128 : Numerics.SpanFeatureBounds (atomOwner ⟨128,by decide⟩) (atomSpan ⟨128,by decide⟩) (atomLeft ⟨128,by decide⟩) (atomRight ⟨128,by decide⟩) := by
  have hs : atomSpan ⟨128,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨128,by decide⟩ = (⟨630509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨128,by decide⟩ = (⟨86359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n128_0_0j0
  · exact n128_0_0j1
  · exact n128_0_0j2
  · exact n128_0_0j3
  · exact n128_0_0j4
  · exact n128_0_0j5
  · exact n128_0_0j6
  · exact n128_0_0j7
  · exact n128_0_0j8
  · exact n128_0_0j9
  · exact n128_0_0j10
private theorem n129_0_0j0 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t0
private theorem n129_0_0j1 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t1
private theorem n129_0_0j2 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t2
private theorem n129_0_0j3 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t3
private theorem n129_0_0j5 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t5
private theorem n129_0_0j6 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n129_0_0v (fun _ => activeSpan0) n129_0_0t6
private theorem n129_0_0j7 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t7
private theorem n129_0_0j8 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t8
private theorem n129_0_0j9 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n129_0_0v (by simp) n129_0_0t9
private theorem n129_0_0j4 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue129_valid endpointValue130_valid endpointPass129_4
private theorem n129_0_0j10 : SpanFeatureComponent (atomOwner ⟨129,by decide⟩) 0 (⟨86359,226492416,by decide,by decide⟩ : ℚ) (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue129_valid endpointValue130_valid endpointPass129_10
theorem atomReplay129 : Numerics.SpanFeatureBounds (atomOwner ⟨129,by decide⟩) (atomSpan ⟨129,by decide⟩) (atomLeft ⟨129,by decide⟩) (atomRight ⟨129,by decide⟩) := by
  have hs : atomSpan ⟨129,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨129,by decide⟩ = (⟨86359,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨129,by decide⟩ = (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n129_0_0j0
  · exact n129_0_0j1
  · exact n129_0_0j2
  · exact n129_0_0j3
  · exact n129_0_0j4
  · exact n129_0_0j5
  · exact n129_0_0j6
  · exact n129_0_0j7
  · exact n129_0_0j8
  · exact n129_0_0j9
  · exact n129_0_0j10
private theorem n130_0_0j0 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t0
private theorem n130_0_0j1 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t1
private theorem n130_0_0j2 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t2
private theorem n130_0_0j3 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t3
private theorem n130_0_0j5 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t5
private theorem n130_0_0j6 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n130_0_0v (fun _ => activeSpan0) n130_0_0t6
private theorem n130_0_0j7 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t7
private theorem n130_0_0j8 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t8
private theorem n130_0_0j9 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n130_0_0v (by simp) n130_0_0t9
private theorem n130_0_0j4 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue130_valid endpointValue131_valid endpointPass130_4
private theorem n130_0_0j10 : SpanFeatureComponent (atomOwner ⟨130,by decide⟩) 0 (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) (⟨2057,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue130_valid endpointValue131_valid endpointPass130_10
theorem atomReplay130 : Numerics.SpanFeatureBounds (atomOwner ⟨130,by decide⟩) (atomSpan ⟨130,by decide⟩) (atomLeft ⟨130,by decide⟩) (atomRight ⟨130,by decide⟩) := by
  have hs : atomSpan ⟨130,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨130,by decide⟩ = (⟨17521381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨130,by decide⟩ = (⟨2057,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n130_0_0j0
  · exact n130_0_0j1
  · exact n130_0_0j2
  · exact n130_0_0j3
  · exact n130_0_0j4
  · exact n130_0_0j5
  · exact n130_0_0j6
  · exact n130_0_0j7
  · exact n130_0_0j8
  · exact n130_0_0j9
  · exact n130_0_0j10
private theorem n131_0_0j0 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t0
private theorem n131_0_0j1 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t1
private theorem n131_0_0j2 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t2
private theorem n131_0_0j3 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t3
private theorem n131_0_0j5 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t5
private theorem n131_0_0j6 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n131_0_0v (fun _ => activeSpan0) n131_0_0t6
private theorem n131_0_0j7 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t7
private theorem n131_0_0j8 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t8
private theorem n131_0_0j9 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n131_0_0v (by simp) n131_0_0t9
private theorem n131_0_0j4 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue131_valid endpointValue132_valid endpointPass131_4
private theorem n131_0_0j10 : SpanFeatureComponent (atomOwner ⟨131,by decide⟩) 0 (⟨2057,5242880,by decide,by decide⟩ : ℚ) (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue131_valid endpointValue132_valid endpointPass131_10
theorem atomReplay131 : Numerics.SpanFeatureBounds (atomOwner ⟨131,by decide⟩) (atomSpan ⟨131,by decide⟩) (atomLeft ⟨131,by decide⟩) (atomRight ⟨131,by decide⟩) := by
  have hs : atomSpan ⟨131,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨131,by decide⟩ = (⟨2057,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨131,by decide⟩ = (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n131_0_0j0
  · exact n131_0_0j1
  · exact n131_0_0j2
  · exact n131_0_0j3
  · exact n131_0_0j4
  · exact n131_0_0j5
  · exact n131_0_0j6
  · exact n131_0_0j7
  · exact n131_0_0j8
  · exact n131_0_0j9
  · exact n131_0_0j10
private theorem n132_0_0j0 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t0
private theorem n132_0_0j1 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t1
private theorem n132_0_0j2 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t2
private theorem n132_0_0j3 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t3
private theorem n132_0_0j5 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t5
private theorem n132_0_0j6 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n132_0_0v (fun _ => activeSpan0) n132_0_0t6
private theorem n132_0_0j7 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t7
private theorem n132_0_0j8 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t8
private theorem n132_0_0j9 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n132_0_0v (by simp) n132_0_0t9
private theorem n132_0_0j4 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue132_valid endpointValue133_valid endpointPass132_4
private theorem n132_0_0j10 : SpanFeatureComponent (atomOwner ⟨132,by decide⟩) 0 (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue132_valid endpointValue133_valid endpointPass132_10
theorem atomReplay132 : Numerics.SpanFeatureBounds (atomOwner ⟨132,by decide⟩) (atomSpan ⟨132,by decide⟩) (atomLeft ⟨132,by decide⟩) (atomRight ⟨132,by decide⟩) := by
  have hs : atomSpan ⟨132,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨132,by decide⟩ = (⟨18025091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨132,by decide⟩ = (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n132_0_0j0
  · exact n132_0_0j1
  · exact n132_0_0j2
  · exact n132_0_0j3
  · exact n132_0_0j4
  · exact n132_0_0j5
  · exact n132_0_0j6
  · exact n132_0_0j7
  · exact n132_0_0j8
  · exact n132_0_0j9
  · exact n132_0_0j10
private theorem n133_0_0j0 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t0
private theorem n133_0_0j1 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t1
private theorem n133_0_0j2 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t2
private theorem n133_0_0j3 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t3
private theorem n133_0_0j5 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t5
private theorem n133_0_0j6 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n133_0_0v (fun _ => activeSpan0) n133_0_0t6
private theorem n133_0_0j7 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t7
private theorem n133_0_0j8 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t8
private theorem n133_0_0j9 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n133_0_0v (by simp) n133_0_0t9
private theorem n133_0_0j4 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue133_valid endpointValue134_valid endpointPass133_4
private theorem n133_0_0j10 : SpanFeatureComponent (atomOwner ⟨133,by decide⟩) 0 (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) (⟨27459,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue133_valid endpointValue134_valid endpointPass133_10
theorem atomReplay133 : Numerics.SpanFeatureBounds (atomOwner ⟨133,by decide⟩) (atomSpan ⟨133,by decide⟩) (atomLeft ⟨133,by decide⟩) (atomRight ⟨133,by decide⟩) := by
  have hs : atomSpan ⟨133,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨133,by decide⟩ = (⟨2284901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨133,by decide⟩ = (⟨27459,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n133_0_0j0
  · exact n133_0_0j1
  · exact n133_0_0j2
  · exact n133_0_0j3
  · exact n133_0_0j4
  · exact n133_0_0j5
  · exact n133_0_0j6
  · exact n133_0_0j7
  · exact n133_0_0j8
  · exact n133_0_0j9
  · exact n133_0_0j10
private theorem n134_0_0j0 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t0
private theorem n134_0_0j1 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t1
private theorem n134_0_0j2 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t2
private theorem n134_0_0j3 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t3
private theorem n134_0_0j5 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t5
private theorem n134_0_0j6 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n134_0_0v (fun _ => activeSpan0) n134_0_0t6
private theorem n134_0_0j7 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t7
private theorem n134_0_0j8 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t8
private theorem n134_0_0j9 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n134_0_0v (by simp) n134_0_0t9
private theorem n134_0_0j4 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue134_valid endpointValue135_valid endpointPass134_4
private theorem n134_0_0j10 : SpanFeatureComponent (atomOwner ⟨134,by decide⟩) 0 (⟨27459,67108864,by decide,by decide⟩ : ℚ) (⟨36703,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue134_valid endpointValue135_valid endpointPass134_10
theorem atomReplay134 : Numerics.SpanFeatureBounds (atomOwner ⟨134,by decide⟩) (atomSpan ⟨134,by decide⟩) (atomLeft ⟨134,by decide⟩) (atomRight ⟨134,by decide⟩) := by
  have hs : atomSpan ⟨134,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨134,by decide⟩ = (⟨27459,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨134,by decide⟩ = (⟨36703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n134_0_0j0
  · exact n134_0_0j1
  · exact n134_0_0j2
  · exact n134_0_0j3
  · exact n134_0_0j4
  · exact n134_0_0j5
  · exact n134_0_0j6
  · exact n134_0_0j7
  · exact n134_0_0j8
  · exact n134_0_0j9
  · exact n134_0_0j10
private theorem n135_0_0j0 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t0
private theorem n135_0_0j1 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t1
private theorem n135_0_0j2 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t2
private theorem n135_0_0j3 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t3
private theorem n135_0_0j5 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t5
private theorem n135_0_0j6 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n135_0_0v (fun _ => activeSpan0) n135_0_0t6
private theorem n135_0_0j7 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t7
private theorem n135_0_0j8 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t8
private theorem n135_0_0j9 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n135_0_0v (by simp) n135_0_0t9
private theorem n135_0_0j4 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue135_valid endpointValue136_valid endpointPass135_4
private theorem n135_0_0j10 : SpanFeatureComponent (atomOwner ⟨135,by decide⟩) 0 (⟨36703,88473600,by decide,by decide⟩ : ℚ) (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue135_valid endpointValue136_valid endpointPass135_10
theorem atomReplay135 : Numerics.SpanFeatureBounds (atomOwner ⟨135,by decide⟩) (atomSpan ⟨135,by decide⟩) (atomLeft ⟨135,by decide⟩) (atomRight ⟨135,by decide⟩) := by
  have hs : atomSpan ⟨135,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨135,by decide⟩ = (⟨36703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨135,by decide⟩ = (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n135_0_0j0
  · exact n135_0_0j1
  · exact n135_0_0j2
  · exact n135_0_0j3
  · exact n135_0_0j4
  · exact n135_0_0j5
  · exact n135_0_0j6
  · exact n135_0_0j7
  · exact n135_0_0j8
  · exact n135_0_0j9
  · exact n135_0_0j10
private theorem n136_0_0j0 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t0
private theorem n136_0_0j1 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t1
private theorem n136_0_0j2 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t2
private theorem n136_0_0j3 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t3
private theorem n136_0_0j5 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t5
private theorem n136_0_0j6 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n136_0_0v (fun _ => activeSpan0) n136_0_0t6
private theorem n136_0_0j7 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t7
private theorem n136_0_0j8 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t8
private theorem n136_0_0j9 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n136_0_0v (by simp) n136_0_0t9
private theorem n136_0_0j4 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue136_valid endpointValue137_valid endpointPass136_4
private theorem n136_0_0j10 : SpanFeatureComponent (atomOwner ⟨136,by decide⟩) 0 (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) (⟨89401,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue136_valid endpointValue137_valid endpointPass136_10
theorem atomReplay136 : Numerics.SpanFeatureBounds (atomOwner ⟨136,by decide⟩) (atomSpan ⟨136,by decide⟩) (atomLeft ⟨136,by decide⟩) (atomRight ⟨136,by decide⟩) := by
  have hs : atomSpan ⟨136,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨136,by decide⟩ = (⟨3810107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨136,by decide⟩ = (⟨89401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n136_0_0j0
  · exact n136_0_0j1
  · exact n136_0_0j2
  · exact n136_0_0j3
  · exact n136_0_0j4
  · exact n136_0_0j5
  · exact n136_0_0j6
  · exact n136_0_0j7
  · exact n136_0_0j8
  · exact n136_0_0j9
  · exact n136_0_0j10
private theorem n137_0_0j0 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t0
private theorem n137_0_0j1 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t1
private theorem n137_0_0j2 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t2
private theorem n137_0_0j3 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t3
private theorem n137_0_0j5 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t5
private theorem n137_0_0j6 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n137_0_0v (fun _ => activeSpan0) n137_0_0t6
private theorem n137_0_0j7 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t7
private theorem n137_0_0j8 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t8
private theorem n137_0_0j9 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n137_0_0v (by simp) n137_0_0t9
private theorem n137_0_0j4 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue137_valid endpointValue138_valid endpointPass137_4
private theorem n137_0_0j10 : SpanFeatureComponent (atomOwner ⟨137,by decide⟩) 0 (⟨89401,209715200,by decide,by decide⟩ : ℚ) (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue137_valid endpointValue138_valid endpointPass137_10
theorem atomReplay137 : Numerics.SpanFeatureBounds (atomOwner ⟨137,by decide⟩) (atomSpan ⟨137,by decide⟩) (atomLeft ⟨137,by decide⟩) (atomRight ⟨137,by decide⟩) := by
  have hs : atomSpan ⟨137,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨137,by decide⟩ = (⟨89401,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨137,by decide⟩ = (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n137_0_0j0
  · exact n137_0_0j1
  · exact n137_0_0j2
  · exact n137_0_0j3
  · exact n137_0_0j4
  · exact n137_0_0j5
  · exact n137_0_0j6
  · exact n137_0_0j7
  · exact n137_0_0j8
  · exact n137_0_0j9
  · exact n137_0_0j10
private theorem n138_0_0j0 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t0
private theorem n138_0_0j1 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t1
private theorem n138_0_0j2 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t2
private theorem n138_0_0j3 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t3
private theorem n138_0_0j5 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t5
private theorem n138_0_0j6 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n138_0_0v (fun _ => activeSpan0) n138_0_0t6
private theorem n138_0_0j7 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t7
private theorem n138_0_0j8 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t8
private theorem n138_0_0j9 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n138_0_0v (by simp) n138_0_0t9
private theorem n138_0_0j4 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue138_valid endpointValue139_valid endpointPass138_4
private theorem n138_0_0j10 : SpanFeatureComponent (atomOwner ⟨138,by decide⟩) 0 (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) (⟨12397,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue138_valid endpointValue139_valid endpointPass138_10
theorem atomReplay138 : Numerics.SpanFeatureBounds (atomOwner ⟨138,by decide⟩) (atomSpan ⟨138,by decide⟩) (atomLeft ⟨138,by decide⟩) (atomRight ⟨138,by decide⟩) := by
  have hs : atomSpan ⟨138,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨138,by decide⟩ = (⟨19572173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨138,by decide⟩ = (⟨12397,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n138_0_0j0
  · exact n138_0_0j1
  · exact n138_0_0j2
  · exact n138_0_0j3
  · exact n138_0_0j4
  · exact n138_0_0j5
  · exact n138_0_0j6
  · exact n138_0_0j7
  · exact n138_0_0j8
  · exact n138_0_0j9
  · exact n138_0_0j10
private theorem n139_0_0j0 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t0
private theorem n139_0_0j1 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t1
private theorem n139_0_0j2 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t2
private theorem n139_0_0j3 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t3
private theorem n139_0_0j5 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t5
private theorem n139_0_0j6 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n139_0_0v (fun _ => activeSpan0) n139_0_0t6
private theorem n139_0_0j7 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t7
private theorem n139_0_0j8 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t8
private theorem n139_0_0j9 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n139_0_0v (by simp) n139_0_0t9
private theorem n139_0_0j4 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue139_valid endpointValue140_valid endpointPass139_4
private theorem n139_0_0j10 : SpanFeatureComponent (atomOwner ⟨139,by decide⟩) 0 (⟨12397,28311552,by decide,by decide⟩ : ℚ) (⟨744433,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue139_valid endpointValue140_valid endpointPass139_10
theorem atomReplay139 : Numerics.SpanFeatureBounds (atomOwner ⟨139,by decide⟩) (atomSpan ⟨139,by decide⟩) (atomLeft ⟨139,by decide⟩) (atomRight ⟨139,by decide⟩) := by
  have hs : atomSpan ⟨139,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨139,by decide⟩ = (⟨12397,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨139,by decide⟩ = (⟨744433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n139_0_0j0
  · exact n139_0_0j1
  · exact n139_0_0j2
  · exact n139_0_0j3
  · exact n139_0_0j4
  · exact n139_0_0j5
  · exact n139_0_0j6
  · exact n139_0_0j7
  · exact n139_0_0j8
  · exact n139_0_0j9
  · exact n139_0_0j10
private theorem n140_0_0j0 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t0
private theorem n140_0_0j1 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t1
private theorem n140_0_0j2 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t2
private theorem n140_0_0j3 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t3
private theorem n140_0_0j5 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t5
private theorem n140_0_0j6 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n140_0_0v (fun _ => activeSpan0) n140_0_0t6
private theorem n140_0_0j7 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t7
private theorem n140_0_0j8 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t8
private theorem n140_0_0j9 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n140_0_0v (by simp) n140_0_0t9
private theorem n140_0_0j4 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue140_valid endpointValue141_valid endpointPass140_4
private theorem n140_0_0j10 : SpanFeatureComponent (atomOwner ⟨140,by decide⟩) 0 (⟨744433,1677721600,by decide,by decide⟩ : ℚ) (⟨509141,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue140_valid endpointValue141_valid endpointPass140_10
theorem atomReplay140 : Numerics.SpanFeatureBounds (atomOwner ⟨140,by decide⟩) (atomSpan ⟨140,by decide⟩) (atomLeft ⟨140,by decide⟩) (atomRight ⟨140,by decide⟩) := by
  have hs : atomSpan ⟨140,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨140,by decide⟩ = (⟨744433,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨140,by decide⟩ = (⟨509141,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n140_0_0j0
  · exact n140_0_0j1
  · exact n140_0_0j2
  · exact n140_0_0j3
  · exact n140_0_0j4
  · exact n140_0_0j5
  · exact n140_0_0j6
  · exact n140_0_0j7
  · exact n140_0_0j8
  · exact n140_0_0j9
  · exact n140_0_0j10
private theorem n141_0_0j0 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t0
private theorem n141_0_0j1 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t1
private theorem n141_0_0j2 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t2
private theorem n141_0_0j3 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t3
private theorem n141_0_0j5 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t5
private theorem n141_0_0j6 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n141_0_0v (fun _ => activeSpan0) n141_0_0t6
private theorem n141_0_0j7 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t7
private theorem n141_0_0j8 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t8
private theorem n141_0_0j9 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n141_0_0v (by simp) n141_0_0t9
private theorem n141_0_0j4 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue141_valid endpointValue142_valid endpointPass141_4
private theorem n141_0_0j10 : SpanFeatureComponent (atomOwner ⟨141,by decide⟩) 0 (⟨509141,1132462080,by decide,by decide⟩ : ℚ) (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue141_valid endpointValue142_valid endpointPass141_10
theorem atomReplay141 : Numerics.SpanFeatureBounds (atomOwner ⟨141,by decide⟩) (atomSpan ⟨141,by decide⟩) (atomLeft ⟨141,by decide⟩) (atomRight ⟨141,by decide⟩) := by
  have hs : atomSpan ⟨141,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨141,by decide⟩ = (⟨509141,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨141,by decide⟩ = (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n141_0_0j0
  · exact n141_0_0j1
  · exact n141_0_0j2
  · exact n141_0_0j3
  · exact n141_0_0j4
  · exact n141_0_0j5
  · exact n141_0_0j6
  · exact n141_0_0j7
  · exact n141_0_0j8
  · exact n141_0_0j9
  · exact n141_0_0j10
private theorem n142_0_0j0 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t0
private theorem n142_0_0j1 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t1
private theorem n142_0_0j2 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t2
private theorem n142_0_0j3 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t3
private theorem n142_0_0j5 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t5
private theorem n142_0_0j6 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n142_0_0v (fun _ => activeSpan0) n142_0_0t6
private theorem n142_0_0j7 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t7
private theorem n142_0_0j8 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t8
private theorem n142_0_0j9 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n142_0_0v (by simp) n142_0_0t9
private theorem n142_0_0j4 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue142_valid endpointValue143_valid endpointPass142_4
private theorem n142_0_0j10 : SpanFeatureComponent (atomOwner ⟨142,by decide⟩) 0 (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) (⟨189,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue142_valid endpointValue143_valid endpointPass142_10
theorem atomReplay142 : Numerics.SpanFeatureBounds (atomOwner ⟨142,by decide⟩) (atomSpan ⟨142,by decide⟩) (atomLeft ⟨142,by decide⟩) (atomRight ⟨142,by decide⟩) := by
  have hs : atomSpan ⟨142,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨142,by decide⟩ = (⟨20633041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨142,by decide⟩ = (⟨189,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n142_0_0j0
  · exact n142_0_0j1
  · exact n142_0_0j2
  · exact n142_0_0j3
  · exact n142_0_0j4
  · exact n142_0_0j5
  · exact n142_0_0j6
  · exact n142_0_0j7
  · exact n142_0_0j8
  · exact n142_0_0j9
  · exact n142_0_0j10
private theorem n143_0_0j0 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t0
private theorem n143_0_0j1 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t1
private theorem n143_0_0j2 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t2
private theorem n143_0_0j3 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t3
private theorem n143_0_0j5 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t5
private theorem n143_0_0j6 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n143_0_0v (fun _ => activeSpan0) n143_0_0t6
private theorem n143_0_0j7 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t7
private theorem n143_0_0j8 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t8
private theorem n143_0_0j9 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n143_0_0v (by simp) n143_0_0t9
private theorem n143_0_0j4 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue143_valid endpointValue144_valid endpointPass143_4
private theorem n143_0_0j10 : SpanFeatureComponent (atomOwner ⟨143,by decide⟩) 0 (⟨189,409600,by decide,by decide⟩ : ℚ) (⟨846887,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue143_valid endpointValue144_valid endpointPass143_10
theorem atomReplay143 : Numerics.SpanFeatureBounds (atomOwner ⟨143,by decide⟩) (atomSpan ⟨143,by decide⟩) (atomLeft ⟨143,by decide⟩) (atomRight ⟨143,by decide⟩) := by
  have hs : atomSpan ⟨143,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨143,by decide⟩ = (⟨189,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨143,by decide⟩ = (⟨846887,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n143_0_0j0
  · exact n143_0_0j1
  · exact n143_0_0j2
  · exact n143_0_0j3
  · exact n143_0_0j4
  · exact n143_0_0j5
  · exact n143_0_0j6
  · exact n143_0_0j7
  · exact n143_0_0j8
  · exact n143_0_0j9
  · exact n143_0_0j10
private theorem n144_0_0j0 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t0
private theorem n144_0_0j1 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t1
private theorem n144_0_0j2 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t2
private theorem n144_0_0j3 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t3
private theorem n144_0_0j5 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t5
private theorem n144_0_0j6 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n144_0_0v (fun _ => activeSpan0) n144_0_0t6
private theorem n144_0_0j7 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t7
private theorem n144_0_0j8 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t8
private theorem n144_0_0j9 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n144_0_0v (by simp) n144_0_0t9
private theorem n144_0_0j4 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue144_valid endpointValue145_valid endpointPass144_4
private theorem n144_0_0j10 : SpanFeatureComponent (atomOwner ⟨144,by decide⟩) 0 (⟨846887,1811939328,by decide,by decide⟩ : ℚ) (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue144_valid endpointValue145_valid endpointPass144_10
theorem atomReplay144 : Numerics.SpanFeatureBounds (atomOwner ⟨144,by decide⟩) (atomSpan ⟨144,by decide⟩) (atomLeft ⟨144,by decide⟩) (atomRight ⟨144,by decide⟩) := by
  have hs : atomSpan ⟨144,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨144,by decide⟩ = (⟨846887,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨144,by decide⟩ = (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n144_0_0j0
  · exact n144_0_0j1
  · exact n144_0_0j2
  · exact n144_0_0j3
  · exact n144_0_0j4
  · exact n144_0_0j5
  · exact n144_0_0j6
  · exact n144_0_0j7
  · exact n144_0_0j8
  · exact n144_0_0j9
  · exact n144_0_0j10
private theorem n145_0_0j0 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t0
private theorem n145_0_0j1 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t1
private theorem n145_0_0j2 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t2
private theorem n145_0_0j3 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t3
private theorem n145_0_0j5 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t5
private theorem n145_0_0j6 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n145_0_0v (fun _ => activeSpan0) n145_0_0t6
private theorem n145_0_0j7 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t7
private theorem n145_0_0j8 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t8
private theorem n145_0_0j9 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n145_0_0v (by simp) n145_0_0t9
private theorem n145_0_0j4 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue145_valid endpointValue146_valid endpointPass145_4
private theorem n145_0_0j10 : SpanFeatureComponent (atomOwner ⟨145,by decide⟩) 0 (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) (⟨160867,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue145_valid endpointValue146_valid endpointPass145_10
theorem atomReplay145 : Numerics.SpanFeatureBounds (atomOwner ⟨145,by decide⟩) (atomSpan ⟨145,by decide⟩) (atomLeft ⟨145,by decide⟩) (atomRight ⟨145,by decide⟩) := by
  have hs : atomSpan ⟨145,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨145,by decide⟩ = (⟨2680487,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨145,by decide⟩ = (⟨160867,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n145_0_0j0
  · exact n145_0_0j1
  · exact n145_0_0j2
  · exact n145_0_0j3
  · exact n145_0_0j4
  · exact n145_0_0j5
  · exact n145_0_0j6
  · exact n145_0_0j7
  · exact n145_0_0j8
  · exact n145_0_0j9
  · exact n145_0_0j10
private theorem n146_0_0j0 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t0
private theorem n146_0_0j1 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t1
private theorem n146_0_0j2 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t2
private theorem n146_0_0j3 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t3
private theorem n146_0_0j5 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t5
private theorem n146_0_0j6 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n146_0_0v (fun _ => activeSpan0) n146_0_0t6
private theorem n146_0_0j7 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t7
private theorem n146_0_0j8 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t8
private theorem n146_0_0j9 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n146_0_0v (by simp) n146_0_0t9
private theorem n146_0_0j4 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue146_valid endpointValue147_valid endpointPass146_4
private theorem n146_0_0j10 : SpanFeatureComponent (atomOwner ⟨146,by decide⟩) 0 (⟨160867,335544320,by decide,by decide⟩ : ℚ) (⟨343619,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue146_valid endpointValue147_valid endpointPass146_10
theorem atomReplay146 : Numerics.SpanFeatureBounds (atomOwner ⟨146,by decide⟩) (atomSpan ⟨146,by decide⟩) (atomLeft ⟨146,by decide⟩) (atomRight ⟨146,by decide⟩) := by
  have hs : atomSpan ⟨146,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨146,by decide⟩ = (⟨160867,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨146,by decide⟩ = (⟨343619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n146_0_0j0
  · exact n146_0_0j1
  · exact n146_0_0j2
  · exact n146_0_0j3
  · exact n146_0_0j4
  · exact n146_0_0j5
  · exact n146_0_0j6
  · exact n146_0_0j7
  · exact n146_0_0j8
  · exact n146_0_0j9
  · exact n146_0_0j10
private theorem n147_0_0j0 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t0
private theorem n147_0_0j1 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t1
private theorem n147_0_0j2 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t2
private theorem n147_0_0j3 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t3
private theorem n147_0_0j5 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t5
private theorem n147_0_0j6 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n147_0_0v (fun _ => activeSpan0) n147_0_0t6
private theorem n147_0_0j7 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t7
private theorem n147_0_0j8 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t8
private theorem n147_0_0j9 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n147_0_0v (by simp) n147_0_0t9
private theorem n147_0_0j4 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue147_valid endpointValue148_valid endpointPass147_4
private theorem n147_0_0j10 : SpanFeatureComponent (atomOwner ⟨147,by decide⟩) 0 (⟨343619,707788800,by decide,by decide⟩ : ℚ) (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue147_valid endpointValue148_valid endpointPass147_10
theorem atomReplay147 : Numerics.SpanFeatureBounds (atomOwner ⟨147,by decide⟩) (atomSpan ⟨147,by decide⟩) (atomLeft ⟨147,by decide⟩) (atomRight ⟨147,by decide⟩) := by
  have hs : atomSpan ⟨147,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨147,by decide⟩ = (⟨343619,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨147,by decide⟩ = (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n147_0_0j0
  · exact n147_0_0j1
  · exact n147_0_0j2
  · exact n147_0_0j3
  · exact n147_0_0j4
  · exact n147_0_0j5
  · exact n147_0_0j6
  · exact n147_0_0j7
  · exact n147_0_0j8
  · exact n147_0_0j9
  · exact n147_0_0j10
private theorem n148_0_0j0 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t0
private theorem n148_0_0j1 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t1
private theorem n148_0_0j2 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t2
private theorem n148_0_0j3 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t3
private theorem n148_0_0j5 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t5
private theorem n148_0_0j6 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n148_0_0v (fun _ => activeSpan0) n148_0_0t6
private theorem n148_0_0j7 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t7
private theorem n148_0_0j8 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t8
private theorem n148_0_0j9 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n148_0_0v (by simp) n148_0_0t9
private theorem n148_0_0j4 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue148_valid endpointValue149_valid endpointPass148_4
private theorem n148_0_0j10 : SpanFeatureComponent (atomOwner ⟨148,by decide⟩) 0 (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) (⟨4175,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue148_valid endpointValue149_valid endpointPass148_10
theorem atomReplay148 : Numerics.SpanFeatureBounds (atomOwner ⟨148,by decide⟩) (atomSpan ⟨148,by decide⟩) (atomLeft ⟨148,by decide⟩) (atomRight ⟨148,by decide⟩) := by
  have hs : atomSpan ⟨148,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨148,by decide⟩ = (⟨22267603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨148,by decide⟩ = (⟨4175,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n148_0_0j0
  · exact n148_0_0j1
  · exact n148_0_0j2
  · exact n148_0_0j3
  · exact n148_0_0j4
  · exact n148_0_0j5
  · exact n148_0_0j6
  · exact n148_0_0j7
  · exact n148_0_0j8
  · exact n148_0_0j9
  · exact n148_0_0j10
private theorem n149_0_0j0 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t0
private theorem n149_0_0j1 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t1
private theorem n149_0_0j2 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t2
private theorem n149_0_0j3 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t3
private theorem n149_0_0j5 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t5
private theorem n149_0_0j6 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n149_0_0v (fun _ => activeSpan0) n149_0_0t6
private theorem n149_0_0j7 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t7
private theorem n149_0_0j8 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t8
private theorem n149_0_0j9 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n149_0_0v (by simp) n149_0_0t9
private theorem n149_0_0j4 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue149_valid endpointValue150_valid endpointPass149_4
private theorem n149_0_0j10 : SpanFeatureComponent (atomOwner ⟨149,by decide⟩) 0 (⟨4175,8388608,by decide,by decide⟩ : ℚ) (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue149_valid endpointValue150_valid endpointPass149_10
theorem atomReplay149 : Numerics.SpanFeatureBounds (atomOwner ⟨149,by decide⟩) (atomSpan ⟨149,by decide⟩) (atomLeft ⟨149,by decide⟩) (atomRight ⟨149,by decide⟩) := by
  have hs : atomSpan ⟨149,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨149,by decide⟩ = (⟨4175,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨149,by decide⟩ = (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n149_0_0j0
  · exact n149_0_0j1
  · exact n149_0_0j2
  · exact n149_0_0j3
  · exact n149_0_0j4
  · exact n149_0_0j5
  · exact n149_0_0j6
  · exact n149_0_0j7
  · exact n149_0_0j8
  · exact n149_0_0j9
  · exact n149_0_0j10
private theorem n150_0_0j0 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t0
private theorem n150_0_0j1 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t1
private theorem n150_0_0j2 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t2
private theorem n150_0_0j3 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t3
private theorem n150_0_0j5 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t5
private theorem n150_0_0j6 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n150_0_0v (fun _ => activeSpan0) n150_0_0t6
private theorem n150_0_0j7 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t7
private theorem n150_0_0j8 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t8
private theorem n150_0_0j9 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n150_0_0v (by simp) n150_0_0t9
private theorem n150_0_0j4 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue150_valid endpointValue151_valid endpointPass150_4
private theorem n150_0_0j10 : SpanFeatureComponent (atomOwner ⟨150,by decide⟩) 0 (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) (⟨1805,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue150_valid endpointValue151_valid endpointPass150_10
theorem atomReplay150 : Numerics.SpanFeatureBounds (atomOwner ⟨150,by decide⟩) (atomSpan ⟨150,by decide⟩) (atomLeft ⟨150,by decide⟩) (atomRight ⟨150,by decide⟩) := by
  have hs : atomSpan ⟨150,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨150,by decide⟩ = (⟨22823801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨150,by decide⟩ = (⟨1805,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n150_0_0j0
  · exact n150_0_0j1
  · exact n150_0_0j2
  · exact n150_0_0j3
  · exact n150_0_0j4
  · exact n150_0_0j5
  · exact n150_0_0j6
  · exact n150_0_0j7
  · exact n150_0_0j8
  · exact n150_0_0j9
  · exact n150_0_0j10
private theorem n151_0_0j0 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t0
private theorem n151_0_0j1 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t1
private theorem n151_0_0j2 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t2
private theorem n151_0_0j3 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t3
private theorem n151_0_0j5 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t5
private theorem n151_0_0j6 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n151_0_0v (fun _ => activeSpan0) n151_0_0t6
private theorem n151_0_0j7 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t7
private theorem n151_0_0j8 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t8
private theorem n151_0_0j9 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n151_0_0v (by simp) n151_0_0t9
private theorem n151_0_0j4 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue151_valid endpointValue152_valid endpointPass151_4
private theorem n151_0_0j10 : SpanFeatureComponent (atomOwner ⟨151,by decide⟩) 0 (⟨1805,3538944,by decide,by decide⟩ : ℚ) (⟨866133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue151_valid endpointValue152_valid endpointPass151_10
theorem atomReplay151 : Numerics.SpanFeatureBounds (atomOwner ⟨151,by decide⟩) (atomSpan ⟨151,by decide⟩) (atomLeft ⟨151,by decide⟩) (atomRight ⟨151,by decide⟩) := by
  have hs : atomSpan ⟨151,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨151,by decide⟩ = (⟨1805,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨151,by decide⟩ = (⟨866133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n151_0_0j0
  · exact n151_0_0j1
  · exact n151_0_0j2
  · exact n151_0_0j3
  · exact n151_0_0j4
  · exact n151_0_0j5
  · exact n151_0_0j6
  · exact n151_0_0j7
  · exact n151_0_0j8
  · exact n151_0_0j9
  · exact n151_0_0j10
private theorem n152_0_0j0 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t0
private theorem n152_0_0j1 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t1
private theorem n152_0_0j2 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t2
private theorem n152_0_0j3 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t3
private theorem n152_0_0j5 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t5
private theorem n152_0_0j6 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n152_0_0v (fun _ => activeSpan0) n152_0_0t6
private theorem n152_0_0j7 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t7
private theorem n152_0_0j8 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t8
private theorem n152_0_0j9 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n152_0_0v (by simp) n152_0_0t9
private theorem n152_0_0j4 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue152_valid endpointValue153_valid endpointPass152_4
private theorem n152_0_0j10 : SpanFeatureComponent (atomOwner ⟨152,by decide⟩) 0 (⟨866133,1677721600,by decide,by decide⟩ : ℚ) (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue152_valid endpointValue153_valid endpointPass152_10
theorem atomReplay152 : Numerics.SpanFeatureBounds (atomOwner ⟨152,by decide⟩) (atomSpan ⟨152,by decide⟩) (atomLeft ⟨152,by decide⟩) (atomRight ⟨152,by decide⟩) := by
  have hs : atomSpan ⟨152,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨152,by decide⟩ = (⟨866133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨152,by decide⟩ = (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n152_0_0j0
  · exact n152_0_0j1
  · exact n152_0_0j2
  · exact n152_0_0j3
  · exact n152_0_0j4
  · exact n152_0_0j5
  · exact n152_0_0j6
  · exact n152_0_0j7
  · exact n152_0_0j8
  · exact n152_0_0j9
  · exact n152_0_0j10
private theorem n153_0_0j0 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t0
private theorem n153_0_0j1 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t1
private theorem n153_0_0j2 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t2
private theorem n153_0_0j3 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t3
private theorem n153_0_0j5 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t5
private theorem n153_0_0j6 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n153_0_0v (fun _ => activeSpan0) n153_0_0t6
private theorem n153_0_0j7 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t7
private theorem n153_0_0j8 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t8
private theorem n153_0_0j9 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n153_0_0v (by simp) n153_0_0t9
private theorem n153_0_0j4 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue153_valid endpointValue154_valid endpointPass153_4
private theorem n153_0_0j10 : SpanFeatureComponent (atomOwner ⟨153,by decide⟩) 0 (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) (⟨958117,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue153_valid endpointValue154_valid endpointPass153_10
theorem atomReplay153 : Numerics.SpanFeatureBounds (atomOwner ⟨153,by decide⟩) (atomSpan ⟨153,by decide⟩) (atomLeft ⟨153,by decide⟩) (atomRight ⟨153,by decide⟩) := by
  have hs : atomSpan ⟨153,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨153,by decide⟩ = (⟨2958571,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨153,by decide⟩ = (⟨958117,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n153_0_0j0
  · exact n153_0_0j1
  · exact n153_0_0j2
  · exact n153_0_0j3
  · exact n153_0_0j4
  · exact n153_0_0j5
  · exact n153_0_0j6
  · exact n153_0_0j7
  · exact n153_0_0j8
  · exact n153_0_0j9
  · exact n153_0_0j10
private theorem n154_0_0j0 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t0
private theorem n154_0_0j1 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t1
private theorem n154_0_0j2 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t2
private theorem n154_0_0j3 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t3
private theorem n154_0_0j5 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t5
private theorem n154_0_0j6 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n154_0_0v (fun _ => activeSpan0) n154_0_0t6
private theorem n154_0_0j7 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t7
private theorem n154_0_0j8 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t8
private theorem n154_0_0j9 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n154_0_0v (by simp) n154_0_0t9
private theorem n154_0_0j4 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue154_valid endpointValue155_valid endpointPass154_4
private theorem n154_0_0j10 : SpanFeatureComponent (atomOwner ⟨154,by decide⟩) 0 (⟨958117,1811939328,by decide,by decide⟩ : ℚ) (⟨14027,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue154_valid endpointValue155_valid endpointPass154_10
theorem atomReplay154 : Numerics.SpanFeatureBounds (atomOwner ⟨154,by decide⟩) (atomSpan ⟨154,by decide⟩) (atomLeft ⟨154,by decide⟩) (atomRight ⟨154,by decide⟩) := by
  have hs : atomSpan ⟨154,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨154,by decide⟩ = (⟨958117,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨154,by decide⟩ = (⟨14027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n154_0_0j0
  · exact n154_0_0j1
  · exact n154_0_0j2
  · exact n154_0_0j3
  · exact n154_0_0j4
  · exact n154_0_0j5
  · exact n154_0_0j6
  · exact n154_0_0j7
  · exact n154_0_0j8
  · exact n154_0_0j9
  · exact n154_0_0j10
private theorem n155_0_0j0 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t0
private theorem n155_0_0j1 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t1
private theorem n155_0_0j2 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t2
private theorem n155_0_0j3 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t3
private theorem n155_0_0j5 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t5
private theorem n155_0_0j6 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n155_0_0v (fun _ => activeSpan0) n155_0_0t6
private theorem n155_0_0j7 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t7
private theorem n155_0_0j8 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t8
private theorem n155_0_0j9 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n155_0_0v (by simp) n155_0_0t9
private theorem n155_0_0j4 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue155_valid endpointValue156_valid endpointPass155_4
private theorem n155_0_0j10 : SpanFeatureComponent (atomOwner ⟨155,by decide⟩) 0 (⟨14027,26214400,by decide,by decide⟩ : ℚ) (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue155_valid endpointValue156_valid endpointPass155_10
theorem atomReplay155 : Numerics.SpanFeatureBounds (atomOwner ⟨155,by decide⟩) (atomSpan ⟨155,by decide⟩) (atomLeft ⟨155,by decide⟩) (atomRight ⟨155,by decide⟩) := by
  have hs : atomSpan ⟨155,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨155,by decide⟩ = (⟨14027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨155,by decide⟩ = (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n155_0_0j0
  · exact n155_0_0j1
  · exact n155_0_0j2
  · exact n155_0_0j3
  · exact n155_0_0j4
  · exact n155_0_0j5
  · exact n155_0_0j6
  · exact n155_0_0j7
  · exact n155_0_0j8
  · exact n155_0_0j9
  · exact n155_0_0j10
private theorem n156_0_0j0 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t0
private theorem n156_0_0j1 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t1
private theorem n156_0_0j2 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t2
private theorem n156_0_0j3 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t3
private theorem n156_0_0j5 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t5
private theorem n156_0_0j6 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n156_0_0v (fun _ => activeSpan0) n156_0_0t6
private theorem n156_0_0j7 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t7
private theorem n156_0_0j8 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t8
private theorem n156_0_0j9 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n156_0_0v (by simp) n156_0_0t9
private theorem n156_0_0j4 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue156_valid endpointValue157_valid endpointPass156_4
private theorem n156_0_0j10 : SpanFeatureComponent (atomOwner ⟨156,by decide⟩) 0 (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue156_valid endpointValue157_valid endpointPass156_10
theorem atomReplay156 : Numerics.SpanFeatureBounds (atomOwner ⟨156,by decide⟩) (atomSpan ⟨156,by decide⟩) (atomLeft ⟨156,by decide⟩) (atomRight ⟨156,by decide⟩) := by
  have hs : atomSpan ⟨156,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨156,by decide⟩ = (⟨4905151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨156,by decide⟩ = (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n156_0_0j0
  · exact n156_0_0j1
  · exact n156_0_0j2
  · exact n156_0_0j3
  · exact n156_0_0j4
  · exact n156_0_0j5
  · exact n156_0_0j6
  · exact n156_0_0j7
  · exact n156_0_0j8
  · exact n156_0_0j9
  · exact n156_0_0j10
private theorem n157_0_0j0 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t0
private theorem n157_0_0j1 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t1
private theorem n157_0_0j2 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t2
private theorem n157_0_0j3 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t3
private theorem n157_0_0j5 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t5
private theorem n157_0_0j6 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n157_0_0v (fun _ => activeSpan0) n157_0_0t6
private theorem n157_0_0j7 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t7
private theorem n157_0_0j8 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t8
private theorem n157_0_0j9 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n157_0_0v (by simp) n157_0_0t9
private theorem n157_0_0j4 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue157_valid endpointValue158_valid endpointPass157_4
private theorem n157_0_0j10 : SpanFeatureComponent (atomOwner ⟨157,by decide⟩) 0 (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) (⟨929779,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue157_valid endpointValue158_valid endpointPass157_10
theorem atomReplay157 : Numerics.SpanFeatureBounds (atomOwner ⟨157,by decide⟩) (atomSpan ⟨157,by decide⟩) (atomLeft ⟨157,by decide⟩) (atomRight ⟨157,by decide⟩) := by
  have hs : atomSpan ⟨157,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨157,by decide⟩ = (⟨3101777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨157,by decide⟩ = (⟨929779,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n157_0_0j0
  · exact n157_0_0j1
  · exact n157_0_0j2
  · exact n157_0_0j3
  · exact n157_0_0j4
  · exact n157_0_0j5
  · exact n157_0_0j6
  · exact n157_0_0j7
  · exact n157_0_0j8
  · exact n157_0_0j9
  · exact n157_0_0j10
private theorem n158_0_0j0 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t0
private theorem n158_0_0j1 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t1
private theorem n158_0_0j2 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t2
private theorem n158_0_0j3 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t3
private theorem n158_0_0j5 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t5
private theorem n158_0_0j6 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n158_0_0v (fun _ => activeSpan0) n158_0_0t6
private theorem n158_0_0j7 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t7
private theorem n158_0_0j8 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t8
private theorem n158_0_0j9 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n158_0_0v (by simp) n158_0_0t9
private theorem n158_0_0j4 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue158_valid endpointValue159_valid endpointPass158_4
private theorem n158_0_0j10 : SpanFeatureComponent (atomOwner ⟨158,by decide⟩) 0 (⟨929779,1677721600,by decide,by decide⟩ : ℚ) (⟨31,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue158_valid endpointValue159_valid endpointPass158_10
theorem atomReplay158 : Numerics.SpanFeatureBounds (atomOwner ⟨158,by decide⟩) (atomSpan ⟨158,by decide⟩) (atomLeft ⟨158,by decide⟩) (atomRight ⟨158,by decide⟩) := by
  have hs : atomSpan ⟨158,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨158,by decide⟩ = (⟨929779,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨158,by decide⟩ = (⟨31,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n158_0_0j0
  · exact n158_0_0j1
  · exact n158_0_0j2
  · exact n158_0_0j3
  · exact n158_0_0j4
  · exact n158_0_0j5
  · exact n158_0_0j6
  · exact n158_0_0j7
  · exact n158_0_0j8
  · exact n158_0_0j9
  · exact n158_0_0j10
private theorem n159_0_0j0 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t0
private theorem n159_0_0j1 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t1
private theorem n159_0_0j2 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t2
private theorem n159_0_0j3 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t3
private theorem n159_0_0j5 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t5
private theorem n159_0_0j6 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n159_0_0v (fun _ => activeSpan0) n159_0_0t6
private theorem n159_0_0j7 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t7
private theorem n159_0_0j8 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t8
private theorem n159_0_0j9 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n159_0_0v (by simp) n159_0_0t9
private theorem n159_0_0j4 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue159_valid endpointValue160_valid endpointPass159_4
private theorem n159_0_0j10 : SpanFeatureComponent (atomOwner ⟨159,by decide⟩) 0 (⟨31,55296,by decide,by decide⟩ : ℚ) (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue159_valid endpointValue160_valid endpointPass159_10
theorem atomReplay159 : Numerics.SpanFeatureBounds (atomOwner ⟨159,by decide⟩) (atomSpan ⟨159,by decide⟩) (atomLeft ⟨159,by decide⟩) (atomRight ⟨159,by decide⟩) := by
  have hs : atomSpan ⟨159,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨159,by decide⟩ = (⟨31,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨159,by decide⟩ = (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n159_0_0j0
  · exact n159_0_0j1
  · exact n159_0_0j2
  · exact n159_0_0j3
  · exact n159_0_0j4
  · exact n159_0_0j5
  · exact n159_0_0j6
  · exact n159_0_0j7
  · exact n159_0_0j8
  · exact n159_0_0j9
  · exact n159_0_0j10

theorem replayPart4 : CoversIndices AtomReplayed 128 160 := by
  refine coversIndices_of_fin (P := AtomReplayed) 128 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay128
  · intro h
    exact atomReplay129
  · intro h
    exact atomReplay130
  · intro h
    exact atomReplay131
  · intro h
    exact atomReplay132
  · intro h
    exact atomReplay133
  · intro h
    exact atomReplay134
  · intro h
    exact atomReplay135
  · intro h
    exact atomReplay136
  · intro h
    exact atomReplay137
  · intro h
    exact atomReplay138
  · intro h
    exact atomReplay139
  · intro h
    exact atomReplay140
  · intro h
    exact atomReplay141
  · intro h
    exact atomReplay142
  · intro h
    exact atomReplay143
  · intro h
    exact atomReplay144
  · intro h
    exact atomReplay145
  · intro h
    exact atomReplay146
  · intro h
    exact atomReplay147
  · intro h
    exact atomReplay148
  · intro h
    exact atomReplay149
  · intro h
    exact atomReplay150
  · intro h
    exact atomReplay151
  · intro h
    exact atomReplay152
  · intro h
    exact atomReplay153
  · intro h
    exact atomReplay154
  · intro h
    exact atomReplay155
  · intro h
    exact atomReplay156
  · intro h
    exact atomReplay157
  · intro h
    exact atomReplay158
  · intro h
    exact atomReplay159
end Frankl.CertificateFeature
