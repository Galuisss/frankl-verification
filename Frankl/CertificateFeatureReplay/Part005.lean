import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part005
import Frankl.CertificateFeatureReplay.Part003
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n160_0_0j0 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t0
private theorem n160_0_0j1 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t1
private theorem n160_0_0j2 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t2
private theorem n160_0_0j3 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t3
private theorem n160_0_0j5 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t5
private theorem n160_0_0j6 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n160_0_0v (fun _ => activeSpan0) n160_0_0t6
private theorem n160_0_0j7 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t7
private theorem n160_0_0j8 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t8
private theorem n160_0_0j9 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n160_0_0v (by simp) n160_0_0t9
private theorem n160_0_0j4 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue160_valid endpointValue161_valid endpointPass160_4
private theorem n160_0_0j10 : SpanFeatureComponent (atomOwner ⟨160,by decide⟩) 0 (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) (⟨24057,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue160_valid endpointValue161_valid endpointPass160_10
theorem atomReplay160 : Numerics.SpanFeatureBounds (atomOwner ⟨160,by decide⟩) (atomSpan ⟨160,by decide⟩) (atomLeft ⟨160,by decide⟩) (atomRight ⟨160,by decide⟩) := by
  have hs : atomSpan ⟨160,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨160,by decide⟩ = (⟨25687711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨160,by decide⟩ = (⟨24057,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n160_0_0j0
  · exact n160_0_0j1
  · exact n160_0_0j2
  · exact n160_0_0j3
  · exact n160_0_0j4
  · exact n160_0_0j5
  · exact n160_0_0j6
  · exact n160_0_0j7
  · exact n160_0_0j8
  · exact n160_0_0j9
  · exact n160_0_0j10
private theorem n161_0_0j0 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t0
private theorem n161_0_0j1 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t1
private theorem n161_0_0j2 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t2
private theorem n161_0_0j3 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t3
private theorem n161_0_0j5 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t5
private theorem n161_0_0j6 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n161_0_0v (fun _ => activeSpan0) n161_0_0t6
private theorem n161_0_0j7 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t7
private theorem n161_0_0j8 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t8
private theorem n161_0_0j9 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n161_0_0v (by simp) n161_0_0t9
private theorem n161_0_0j4 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue161_valid endpointValue162_valid endpointPass161_4
private theorem n161_0_0j10 : SpanFeatureComponent (atomOwner ⟨161,by decide⟩) 0 (⟨24057,41943040,by decide,by decide⟩ : ℚ) (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue161_valid endpointValue162_valid endpointPass161_10
theorem atomReplay161 : Numerics.SpanFeatureBounds (atomOwner ⟨161,by decide⟩) (atomSpan ⟨161,by decide⟩) (atomLeft ⟨161,by decide⟩) (atomRight ⟨161,by decide⟩) := by
  have hs : atomSpan ⟨161,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨161,by decide⟩ = (⟨24057,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨161,by decide⟩ = (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n161_0_0j0
  · exact n161_0_0j1
  · exact n161_0_0j2
  · exact n161_0_0j3
  · exact n161_0_0j4
  · exact n161_0_0j5
  · exact n161_0_0j6
  · exact n161_0_0j7
  · exact n161_0_0j8
  · exact n161_0_0j9
  · exact n161_0_0j10
private theorem n162_0_0j0 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t0
private theorem n162_0_0j1 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t1
private theorem n162_0_0j2 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t2
private theorem n162_0_0j3 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t3
private theorem n162_0_0j5 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t5
private theorem n162_0_0j6 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n162_0_0v (fun _ => activeSpan0) n162_0_0t6
private theorem n162_0_0j7 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t7
private theorem n162_0_0j8 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t8
private theorem n162_0_0j9 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n162_0_0v (by simp) n162_0_0t9
private theorem n162_0_0j4 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue162_valid endpointValue163_valid endpointPass162_4
private theorem n162_0_0j10 : SpanFeatureComponent (atomOwner ⟨162,by decide⟩) 0 (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) (⟨415207,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue162_valid endpointValue163_valid endpointPass162_10
theorem atomReplay162 : Numerics.SpanFeatureBounds (atomOwner ⟨162,by decide⟩) (atomSpan ⟨162,by decide⟩) (atomLeft ⟨162,by decide⟩) (atomRight ⟨162,by decide⟩) := by
  have hs : atomSpan ⟨162,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨162,by decide⟩ = (⟨26276741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨162,by decide⟩ = (⟨415207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n162_0_0j0
  · exact n162_0_0j1
  · exact n162_0_0j2
  · exact n162_0_0j3
  · exact n162_0_0j4
  · exact n162_0_0j5
  · exact n162_0_0j6
  · exact n162_0_0j7
  · exact n162_0_0j8
  · exact n162_0_0j9
  · exact n162_0_0j10
private theorem n163_0_0j0 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t0
private theorem n163_0_0j1 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t1
private theorem n163_0_0j2 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t2
private theorem n163_0_0j3 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t3
private theorem n163_0_0j5 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t5
private theorem n163_0_0j6 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n163_0_0v (fun _ => activeSpan0) n163_0_0t6
private theorem n163_0_0j7 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t7
private theorem n163_0_0j8 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t8
private theorem n163_0_0j9 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n163_0_0v (by simp) n163_0_0t9
private theorem n163_0_0j4 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue163_valid endpointValue164_valid endpointPass163_4
private theorem n163_0_0j10 : SpanFeatureComponent (atomOwner ⟨163,by decide⟩) 0 (⟨415207,707788800,by decide,by decide⟩ : ℚ) (⟨39809,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue163_valid endpointValue164_valid endpointPass163_10
theorem atomReplay163 : Numerics.SpanFeatureBounds (atomOwner ⟨163,by decide⟩) (atomSpan ⟨163,by decide⟩) (atomLeft ⟨163,by decide⟩) (atomRight ⟨163,by decide⟩) := by
  have hs : atomSpan ⟨163,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨163,by decide⟩ = (⟨415207,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨163,by decide⟩ = (⟨39809,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n163_0_0j0
  · exact n163_0_0j1
  · exact n163_0_0j2
  · exact n163_0_0j3
  · exact n163_0_0j4
  · exact n163_0_0j5
  · exact n163_0_0j6
  · exact n163_0_0j7
  · exact n163_0_0j8
  · exact n163_0_0j9
  · exact n163_0_0j10
private theorem n164_0_0j0 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t0
private theorem n164_0_0j1 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t1
private theorem n164_0_0j2 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t2
private theorem n164_0_0j3 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t3
private theorem n164_0_0j5 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t5
private theorem n164_0_0j6 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n164_0_0v (fun _ => activeSpan0) n164_0_0t6
private theorem n164_0_0j7 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t7
private theorem n164_0_0j8 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t8
private theorem n164_0_0j9 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n164_0_0v (by simp) n164_0_0t9
private theorem n164_0_0j4 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue164_valid endpointValue165_valid endpointPass164_4
private theorem n164_0_0j10 : SpanFeatureComponent (atomOwner ⟨164,by decide⟩) 0 (⟨39809,67108864,by decide,by decide⟩ : ℚ) (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue164_valid endpointValue165_valid endpointPass164_10
theorem atomReplay164 : Numerics.SpanFeatureBounds (atomOwner ⟨164,by decide⟩) (atomSpan ⟨164,by decide⟩) (atomLeft ⟨164,by decide⟩) (atomRight ⟨164,by decide⟩) := by
  have hs : atomSpan ⟨164,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨164,by decide⟩ = (⟨39809,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨164,by decide⟩ = (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n164_0_0j0
  · exact n164_0_0j1
  · exact n164_0_0j2
  · exact n164_0_0j3
  · exact n164_0_0j4
  · exact n164_0_0j5
  · exact n164_0_0j6
  · exact n164_0_0j7
  · exact n164_0_0j8
  · exact n164_0_0j9
  · exact n164_0_0j10
private theorem n165_0_0j0 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t0
private theorem n165_0_0j1 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t1
private theorem n165_0_0j2 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t2
private theorem n165_0_0j3 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t3
private theorem n165_0_0j5 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t5
private theorem n165_0_0j6 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n165_0_0v (fun _ => activeSpan0) n165_0_0t6
private theorem n165_0_0j7 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t7
private theorem n165_0_0j8 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t8
private theorem n165_0_0j9 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n165_0_0v (by simp) n165_0_0t9
private theorem n165_0_0j4 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue165_valid endpointValue166_valid endpointPass165_4
private theorem n165_0_0j10 : SpanFeatureComponent (atomOwner ⟨165,by decide⟩) 0 (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue165_valid endpointValue166_valid endpointPass165_10
theorem atomReplay165 : Numerics.SpanFeatureBounds (atomOwner ⟨165,by decide⟩) (atomSpan ⟨165,by decide⟩) (atomLeft ⟨165,by decide⟩) (atomRight ⟨165,by decide⟩) := by
  have hs : atomSpan ⟨165,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨165,by decide⟩ = (⟨3396277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨165,by decide⟩ = (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n165_0_0j0
  · exact n165_0_0j1
  · exact n165_0_0j2
  · exact n165_0_0j3
  · exact n165_0_0j4
  · exact n165_0_0j5
  · exact n165_0_0j6
  · exact n165_0_0j7
  · exact n165_0_0j8
  · exact n165_0_0j9
  · exact n165_0_0j10
private theorem n166_0_0j0 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t0
private theorem n166_0_0j1 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t1
private theorem n166_0_0j2 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t2
private theorem n166_0_0j3 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t3
private theorem n166_0_0j5 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t5
private theorem n166_0_0j6 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n166_0_0v (fun _ => activeSpan0) n166_0_0t6
private theorem n166_0_0j7 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t7
private theorem n166_0_0j8 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t8
private theorem n166_0_0j9 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n166_0_0v (by simp) n166_0_0t9
private theorem n166_0_0j4 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue166_valid endpointValue167_valid endpointPass166_4
private theorem n166_0_0j10 : SpanFeatureComponent (atomOwner ⟨166,by decide⟩) 0 (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) (⟨2009,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue166_valid endpointValue167_valid endpointPass166_10
theorem atomReplay166 : Numerics.SpanFeatureBounds (atomOwner ⟨166,by decide⟩) (atomSpan ⟨166,by decide⟩) (atomLeft ⟨166,by decide⟩) (atomRight ⟨166,by decide⟩) := by
  have hs : atomSpan ⟨166,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨166,by decide⟩ = (⟨5494133,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨166,by decide⟩ = (⟨2009,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n166_0_0j0
  · exact n166_0_0j1
  · exact n166_0_0j2
  · exact n166_0_0j3
  · exact n166_0_0j4
  · exact n166_0_0j5
  · exact n166_0_0j6
  · exact n166_0_0j7
  · exact n166_0_0j8
  · exact n166_0_0j9
  · exact n166_0_0j10
private theorem n167_0_0j0 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t0
private theorem n167_0_0j1 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t1
private theorem n167_0_0j2 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t2
private theorem n167_0_0j3 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t3
private theorem n167_0_0j5 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t5
private theorem n167_0_0j6 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n167_0_0v (fun _ => activeSpan0) n167_0_0t6
private theorem n167_0_0j7 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t7
private theorem n167_0_0j8 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t8
private theorem n167_0_0j9 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n167_0_0v (by simp) n167_0_0t9
private theorem n167_0_0j4 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion4.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue167_valid endpointValue168_valid endpointPass167_4
private theorem n167_0_0j10 : SpanFeatureComponent (atomOwner ⟨167,by decide⟩) 0 (⟨2009,3276800,by decide,by decide⟩ : ℚ) (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion225.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue167_valid endpointValue168_valid endpointPass167_10
theorem atomReplay167 : Numerics.SpanFeatureBounds (atomOwner ⟨167,by decide⟩) (atomSpan ⟨167,by decide⟩) (atomLeft ⟨167,by decide⟩) (atomRight ⟨167,by decide⟩) := by
  have hs : atomSpan ⟨167,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨167,by decide⟩ = (⟨2009,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨167,by decide⟩ = (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n167_0_0j0
  · exact n167_0_0j1
  · exact n167_0_0j2
  · exact n167_0_0j3
  · exact n167_0_0j4
  · exact n167_0_0j5
  · exact n167_0_0j6
  · exact n167_0_0j7
  · exact n167_0_0j8
  · exact n167_0_0j9
  · exact n167_0_0j10
private theorem n168_0_0j0 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t0
private theorem n168_0_0j1 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t1
private theorem n168_0_0j2 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t2
private theorem n168_0_0j3 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t3
private theorem n168_0_0j4 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t4
private theorem n168_0_0j5 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t5
private theorem n168_0_0j6 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n168_0_0v (fun _ => activeSpan0) n168_0_0t6
private theorem n168_0_0j7 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t7
private theorem n168_0_0j8 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t8
private theorem n168_0_0j9 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t9
private theorem n168_0_0j10 : SpanFeatureComponent (atomOwner ⟨168,by decide⟩) 0 (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) (⟨141899,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n168_0_0v (by simp) n168_0_0t10
theorem atomReplay168 : Numerics.SpanFeatureBounds (atomOwner ⟨168,by decide⟩) (atomSpan ⟨168,by decide⟩) (atomLeft ⟨168,by decide⟩) (atomRight ⟨168,by decide⟩) := by
  have hs : atomSpan ⟨168,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨168,by decide⟩ = (⟨28075463,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨168,by decide⟩ = (⟨141899,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n168_0_0j0
  · exact n168_0_0j1
  · exact n168_0_0j2
  · exact n168_0_0j3
  · exact n168_0_0j4
  · exact n168_0_0j5
  · exact n168_0_0j6
  · exact n168_0_0j7
  · exact n168_0_0j8
  · exact n168_0_0j9
  · exact n168_0_0j10
private theorem n169_0_0j0 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t0
private theorem n169_0_0j1 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t1
private theorem n169_0_0j2 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t2
private theorem n169_0_0j3 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t3
private theorem n169_0_0j5 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t5
private theorem n169_0_0j6 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n169_0_0v (fun _ => activeSpan0) n169_0_0t6
private theorem n169_0_0j7 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t7
private theorem n169_0_0j8 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t8
private theorem n169_0_0j9 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n169_0_0v (by simp) n169_0_0t9
private theorem n169_0_0j4 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue169_valid endpointValue170_valid endpointPass169_4
private theorem n169_0_0j10 : SpanFeatureComponent (atomOwner ⟨169,by decide⟩) 0 (⟨141899,226492416,by decide,by decide⟩ : ℚ) (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue169_valid endpointValue170_valid endpointPass169_10
theorem atomReplay169 : Numerics.SpanFeatureBounds (atomOwner ⟨169,by decide⟩) (atomSpan ⟨169,by decide⟩) (atomLeft ⟨169,by decide⟩) (atomRight ⟨169,by decide⟩) := by
  have hs : atomSpan ⟨169,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨169,by decide⟩ = (⟨141899,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨169,by decide⟩ = (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n169_0_0j0
  · exact n169_0_0j1
  · exact n169_0_0j2
  · exact n169_0_0j3
  · exact n169_0_0j4
  · exact n169_0_0j5
  · exact n169_0_0j6
  · exact n169_0_0j7
  · exact n169_0_0j8
  · exact n169_0_0j9
  · exact n169_0_0j10
private theorem n170_0_0j0 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t0
private theorem n170_0_0j1 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t1
private theorem n170_0_0j2 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t2
private theorem n170_0_0j3 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t3
private theorem n170_0_0j5 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t5
private theorem n170_0_0j6 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n170_0_0v (fun _ => activeSpan0) n170_0_0t6
private theorem n170_0_0j7 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t7
private theorem n170_0_0j8 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t8
private theorem n170_0_0j9 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n170_0_0v (by simp) n170_0_0t9
private theorem n170_0_0j4 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue170_valid endpointValue171_valid endpointPass170_4
private theorem n170_0_0j10 : SpanFeatureComponent (atomOwner ⟨170,by decide⟩) 0 (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) (⟨90601,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue170_valid endpointValue171_valid endpointPass170_10
theorem atomReplay170 : Numerics.SpanFeatureBounds (atomOwner ⟨170,by decide⟩) (atomSpan ⟨170,by decide⟩) (atomLeft ⟨170,by decide⟩) (atomRight ⟨170,by decide⟩) := by
  have hs : atomSpan ⟨170,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨170,by decide⟩ = (⟨1062423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨170,by decide⟩ = (⟨90601,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n170_0_0j0
  · exact n170_0_0j1
  · exact n170_0_0j2
  · exact n170_0_0j3
  · exact n170_0_0j4
  · exact n170_0_0j5
  · exact n170_0_0j6
  · exact n170_0_0j7
  · exact n170_0_0j8
  · exact n170_0_0j9
  · exact n170_0_0j10
private theorem n171_0_0j0 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t0
private theorem n171_0_0j1 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t1
private theorem n171_0_0j2 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t2
private theorem n171_0_0j3 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t3
private theorem n171_0_0j5 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t5
private theorem n171_0_0j6 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n171_0_0v (fun _ => activeSpan0) n171_0_0t6
private theorem n171_0_0j7 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t7
private theorem n171_0_0j8 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t8
private theorem n171_0_0j9 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n171_0_0v (by simp) n171_0_0t9
private theorem n171_0_0j4 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue171_valid endpointValue172_valid endpointPass171_4
private theorem n171_0_0j10 : SpanFeatureComponent (atomOwner ⟨171,by decide⟩) 0 (⟨90601,141557760,by decide,by decide⟩ : ℚ) (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue171_valid endpointValue172_valid endpointPass171_10
theorem atomReplay171 : Numerics.SpanFeatureBounds (atomOwner ⟨171,by decide⟩) (atomSpan ⟨171,by decide⟩) (atomLeft ⟨171,by decide⟩) (atomRight ⟨171,by decide⟩) := by
  have hs : atomSpan ⟨171,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨171,by decide⟩ = (⟨90601,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨171,by decide⟩ = (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n171_0_0j0
  · exact n171_0_0j1
  · exact n171_0_0j2
  · exact n171_0_0j3
  · exact n171_0_0j4
  · exact n171_0_0j5
  · exact n171_0_0j6
  · exact n171_0_0j7
  · exact n171_0_0j8
  · exact n171_0_0j9
  · exact n171_0_0j10
private theorem n172_0_0j0 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t0
private theorem n172_0_0j1 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t1
private theorem n172_0_0j2 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t2
private theorem n172_0_0j3 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t3
private theorem n172_0_0j5 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t5
private theorem n172_0_0j6 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n172_0_0v (fun _ => activeSpan0) n172_0_0t6
private theorem n172_0_0j7 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t7
private theorem n172_0_0j8 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t8
private theorem n172_0_0j9 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n172_0_0v (by simp) n172_0_0t9
private theorem n172_0_0j4 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue172_valid endpointValue173_valid endpointPass172_4
private theorem n172_0_0j10 : SpanFeatureComponent (atomOwner ⟨172,by decide⟩) 0 (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) (⟨137083,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue172_valid endpointValue173_valid endpointPass172_10
theorem atomReplay172 : Numerics.SpanFeatureBounds (atomOwner ⟨172,by decide⟩) (atomSpan ⟨172,by decide⟩) (atomLeft ⟨172,by decide⟩) (atomRight ⟨172,by decide⟩) := by
  have hs : atomSpan ⟨172,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨172,by decide⟩ = (⟨29300491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨172,by decide⟩ = (⟨137083,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n172_0_0j0
  · exact n172_0_0j1
  · exact n172_0_0j2
  · exact n172_0_0j3
  · exact n172_0_0j4
  · exact n172_0_0j5
  · exact n172_0_0j6
  · exact n172_0_0j7
  · exact n172_0_0j8
  · exact n172_0_0j9
  · exact n172_0_0j10
private theorem n173_0_0j0 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t0
private theorem n173_0_0j1 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t1
private theorem n173_0_0j2 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t2
private theorem n173_0_0j3 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t3
private theorem n173_0_0j5 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t5
private theorem n173_0_0j6 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n173_0_0v (fun _ => activeSpan0) n173_0_0t6
private theorem n173_0_0j7 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t7
private theorem n173_0_0j8 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t8
private theorem n173_0_0j9 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n173_0_0v (by simp) n173_0_0t9
private theorem n173_0_0j4 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue173_valid endpointValue174_valid endpointPass173_4
private theorem n173_0_0j10 : SpanFeatureComponent (atomOwner ⟨173,by decide⟩) 0 (⟨137083,209715200,by decide,by decide⟩ : ℚ) (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue173_valid endpointValue174_valid endpointPass173_10
theorem atomReplay173 : Numerics.SpanFeatureBounds (atomOwner ⟨173,by decide⟩) (atomSpan ⟨173,by decide⟩) (atomLeft ⟨173,by decide⟩) (atomRight ⟨173,by decide⟩) := by
  have hs : atomSpan ⟨173,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨173,by decide⟩ = (⟨137083,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨173,by decide⟩ = (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n173_0_0j0
  · exact n173_0_0j1
  · exact n173_0_0j2
  · exact n173_0_0j3
  · exact n173_0_0j4
  · exact n173_0_0j5
  · exact n173_0_0j6
  · exact n173_0_0j7
  · exact n173_0_0j8
  · exact n173_0_0j9
  · exact n173_0_0j10
private theorem n174_0_0j0 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t0
private theorem n174_0_0j1 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t1
private theorem n174_0_0j2 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t2
private theorem n174_0_0j3 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t3
private theorem n174_0_0j5 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t5
private theorem n174_0_0j6 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n174_0_0v (fun _ => activeSpan0) n174_0_0t6
private theorem n174_0_0j7 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t7
private theorem n174_0_0j8 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t8
private theorem n174_0_0j9 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n174_0_0v (by simp) n174_0_0t9
private theorem n174_0_0j4 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue174_valid endpointValue175_valid endpointPass174_4
private theorem n174_0_0j10 : SpanFeatureComponent (atomOwner ⟨174,by decide⟩) 0 (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) (⟨7381,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue174_valid endpointValue175_valid endpointPass174_10
theorem atomReplay174 : Numerics.SpanFeatureBounds (atomOwner ⟨174,by decide⟩) (atomSpan ⟨174,by decide⟩) (atomLeft ⟨174,by decide⟩) (atomRight ⟨174,by decide⟩) := by
  have hs : atomSpan ⟨174,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨174,by decide⟩ = (⟨1196825,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨174,by decide⟩ = (⟨7381,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n174_0_0j0
  · exact n174_0_0j1
  · exact n174_0_0j2
  · exact n174_0_0j3
  · exact n174_0_0j4
  · exact n174_0_0j5
  · exact n174_0_0j6
  · exact n174_0_0j7
  · exact n174_0_0j8
  · exact n174_0_0j9
  · exact n174_0_0j10
private theorem n175_0_0j0 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t0
private theorem n175_0_0j1 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t1
private theorem n175_0_0j2 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t2
private theorem n175_0_0j3 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t3
private theorem n175_0_0j5 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t5
private theorem n175_0_0j6 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n175_0_0v (fun _ => activeSpan0) n175_0_0t6
private theorem n175_0_0j7 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t7
private theorem n175_0_0j8 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t8
private theorem n175_0_0j9 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n175_0_0v (by simp) n175_0_0t9
private theorem n175_0_0j4 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue175_valid endpointValue176_valid endpointPass175_4
private theorem n175_0_0j10 : SpanFeatureComponent (atomOwner ⟨175,by decide⟩) 0 (⟨7381,11059200,by decide,by decide⟩ : ℚ) (⟨45253,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue175_valid endpointValue176_valid endpointPass175_10
theorem atomReplay175 : Numerics.SpanFeatureBounds (atomOwner ⟨175,by decide⟩) (atomSpan ⟨175,by decide⟩) (atomLeft ⟨175,by decide⟩) (atomRight ⟨175,by decide⟩) := by
  have hs : atomSpan ⟨175,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨175,by decide⟩ = (⟨7381,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨175,by decide⟩ = (⟨45253,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n175_0_0j0
  · exact n175_0_0j1
  · exact n175_0_0j2
  · exact n175_0_0j3
  · exact n175_0_0j4
  · exact n175_0_0j5
  · exact n175_0_0j6
  · exact n175_0_0j7
  · exact n175_0_0j8
  · exact n175_0_0j9
  · exact n175_0_0j10
private theorem n176_0_0j0 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t0
private theorem n176_0_0j1 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t1
private theorem n176_0_0j2 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t2
private theorem n176_0_0j3 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t3
private theorem n176_0_0j5 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t5
private theorem n176_0_0j6 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n176_0_0v (fun _ => activeSpan0) n176_0_0t6
private theorem n176_0_0j7 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t7
private theorem n176_0_0j8 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t8
private theorem n176_0_0j9 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n176_0_0v (by simp) n176_0_0t9
private theorem n176_0_0j4 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue176_valid endpointValue177_valid endpointPass176_4
private theorem n176_0_0j10 : SpanFeatureComponent (atomOwner ⟨176,by decide⟩) 0 (⟨45253,67108864,by decide,by decide⟩ : ℚ) (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue176_valid endpointValue177_valid endpointPass176_10
theorem atomReplay176 : Numerics.SpanFeatureBounds (atomOwner ⟨176,by decide⟩) (atomSpan ⟨176,by decide⟩) (atomLeft ⟨176,by decide⟩) (atomRight ⟨176,by decide⟩) := by
  have hs : atomSpan ⟨176,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨176,by decide⟩ = (⟨45253,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨176,by decide⟩ = (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n176_0_0j0
  · exact n176_0_0j1
  · exact n176_0_0j2
  · exact n176_0_0j3
  · exact n176_0_0j4
  · exact n176_0_0j5
  · exact n176_0_0j6
  · exact n176_0_0j7
  · exact n176_0_0j8
  · exact n176_0_0j9
  · exact n176_0_0j10
private theorem n177_0_0j0 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t0
private theorem n177_0_0j1 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t1
private theorem n177_0_0j2 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t2
private theorem n177_0_0j3 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t3
private theorem n177_0_0j5 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t5
private theorem n177_0_0j6 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n177_0_0v (fun _ => activeSpan0) n177_0_0t6
private theorem n177_0_0j7 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t7
private theorem n177_0_0j8 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t8
private theorem n177_0_0j9 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n177_0_0v (by simp) n177_0_0t9
private theorem n177_0_0j4 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue177_valid endpointValue178_valid endpointPass177_4
private theorem n177_0_0j10 : SpanFeatureComponent (atomOwner ⟨177,by decide⟩) 0 (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue177_valid endpointValue178_valid endpointPass177_10
theorem atomReplay177 : Numerics.SpanFeatureBounds (atomOwner ⟨177,by decide⟩) (atomSpan ⟨177,by decide⟩) (atomLeft ⟨177,by decide⟩) (atomRight ⟨177,by decide⟩) := by
  have hs : atomSpan ⟨177,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨177,by decide⟩ = (⟨3857527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨177,by decide⟩ = (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n177_0_0j0
  · exact n177_0_0j1
  · exact n177_0_0j2
  · exact n177_0_0j3
  · exact n177_0_0j4
  · exact n177_0_0j5
  · exact n177_0_0j6
  · exact n177_0_0j7
  · exact n177_0_0j8
  · exact n177_0_0j9
  · exact n177_0_0j10
private theorem n178_0_0j0 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t0
private theorem n178_0_0j1 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t1
private theorem n178_0_0j2 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t2
private theorem n178_0_0j3 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t3
private theorem n178_0_0j5 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t5
private theorem n178_0_0j6 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n178_0_0v (fun _ => activeSpan0) n178_0_0t6
private theorem n178_0_0j7 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t7
private theorem n178_0_0j8 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t8
private theorem n178_0_0j9 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n178_0_0v (by simp) n178_0_0t9
private theorem n178_0_0j4 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue178_valid endpointValue179_valid endpointPass178_4
private theorem n178_0_0j10 : SpanFeatureComponent (atomOwner ⟨178,by decide⟩) 0 (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) (⟨729,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue178_valid endpointValue179_valid endpointPass178_10
theorem atomReplay178 : Numerics.SpanFeatureBounds (atomOwner ⟨178,by decide⟩) (atomSpan ⟨178,by decide⟩) (atomLeft ⟨178,by decide⟩) (atomRight ⟨178,by decide⟩) := by
  have hs : atomSpan ⟨178,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨178,by decide⟩ = (⟨31175893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨178,by decide⟩ = (⟨729,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n178_0_0j0
  · exact n178_0_0j1
  · exact n178_0_0j2
  · exact n178_0_0j3
  · exact n178_0_0j4
  · exact n178_0_0j5
  · exact n178_0_0j6
  · exact n178_0_0j7
  · exact n178_0_0j8
  · exact n178_0_0j9
  · exact n178_0_0j10
private theorem n179_0_0j0 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t0
private theorem n179_0_0j1 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t1
private theorem n179_0_0j2 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t2
private theorem n179_0_0j3 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t3
private theorem n179_0_0j5 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t5
private theorem n179_0_0j6 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n179_0_0v (fun _ => activeSpan0) n179_0_0t6
private theorem n179_0_0j7 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t7
private theorem n179_0_0j8 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t8
private theorem n179_0_0j9 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n179_0_0v (by simp) n179_0_0t9
private theorem n179_0_0j4 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue179_valid endpointValue180_valid endpointPass179_4
private theorem n179_0_0j10 : SpanFeatureComponent (atomOwner ⟨179,by decide⟩) 0 (⟨729,1048576,by decide,by decide⟩ : ℚ) (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue179_valid endpointValue180_valid endpointPass179_10
theorem atomReplay179 : Numerics.SpanFeatureBounds (atomOwner ⟨179,by decide⟩) (atomSpan ⟨179,by decide⟩) (atomLeft ⟨179,by decide⟩) (atomRight ⟨179,by decide⟩) := by
  have hs : atomSpan ⟨179,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨179,by decide⟩ = (⟨729,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨179,by decide⟩ = (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n179_0_0j0
  · exact n179_0_0j1
  · exact n179_0_0j2
  · exact n179_0_0j3
  · exact n179_0_0j4
  · exact n179_0_0j5
  · exact n179_0_0j6
  · exact n179_0_0j7
  · exact n179_0_0j8
  · exact n179_0_0j9
  · exact n179_0_0j10
private theorem n180_0_0j0 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t0
private theorem n180_0_0j1 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t1
private theorem n180_0_0j2 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t2
private theorem n180_0_0j3 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t3
private theorem n180_0_0j5 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t5
private theorem n180_0_0j6 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n180_0_0v (fun _ => activeSpan0) n180_0_0t6
private theorem n180_0_0j7 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t7
private theorem n180_0_0j8 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t8
private theorem n180_0_0j9 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n180_0_0v (by simp) n180_0_0t9
private theorem n180_0_0j4 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue180_valid endpointValue181_valid endpointPass180_4
private theorem n180_0_0j10 : SpanFeatureComponent (atomOwner ⟨180,by decide⟩) 0 (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) (⟨803257,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue180_valid endpointValue181_valid endpointPass180_10
theorem atomReplay180 : Numerics.SpanFeatureBounds (atomOwner ⟨180,by decide⟩) (atomSpan ⟨180,by decide⟩) (atomLeft ⟨180,by decide⟩) (atomRight ⟨180,by decide⟩) := by
  have hs : atomSpan ⟨180,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨180,by decide⟩ = (⟨31810931,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨180,by decide⟩ = (⟨803257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n180_0_0j0
  · exact n180_0_0j1
  · exact n180_0_0j2
  · exact n180_0_0j3
  · exact n180_0_0j4
  · exact n180_0_0j5
  · exact n180_0_0j6
  · exact n180_0_0j7
  · exact n180_0_0j8
  · exact n180_0_0j9
  · exact n180_0_0j10
private theorem n181_0_0j0 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t0
private theorem n181_0_0j1 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t1
private theorem n181_0_0j2 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t2
private theorem n181_0_0j3 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t3
private theorem n181_0_0j5 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t5
private theorem n181_0_0j6 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n181_0_0v (fun _ => activeSpan0) n181_0_0t6
private theorem n181_0_0j7 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t7
private theorem n181_0_0j8 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t8
private theorem n181_0_0j9 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n181_0_0v (by simp) n181_0_0t9
private theorem n181_0_0j4 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue181_valid endpointValue182_valid endpointPass181_4
private theorem n181_0_0j10 : SpanFeatureComponent (atomOwner ⟨181,by decide⟩) 0 (⟨803257,1132462080,by decide,by decide⟩ : ℚ) (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue181_valid endpointValue182_valid endpointPass181_10
theorem atomReplay181 : Numerics.SpanFeatureBounds (atomOwner ⟨181,by decide⟩) (atomSpan ⟨181,by decide⟩) (atomLeft ⟨181,by decide⟩) (atomRight ⟨181,by decide⟩) := by
  have hs : atomSpan ⟨181,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨181,by decide⟩ = (⟨803257,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨181,by decide⟩ = (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n181_0_0j0
  · exact n181_0_0j1
  · exact n181_0_0j2
  · exact n181_0_0j3
  · exact n181_0_0j4
  · exact n181_0_0j5
  · exact n181_0_0j6
  · exact n181_0_0j7
  · exact n181_0_0j8
  · exact n181_0_0j9
  · exact n181_0_0j10
private theorem n182_0_0j0 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t0
private theorem n182_0_0j1 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t1
private theorem n182_0_0j2 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t2
private theorem n182_0_0j3 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t3
private theorem n182_0_0j5 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t5
private theorem n182_0_0j6 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n182_0_0v (fun _ => activeSpan0) n182_0_0t6
private theorem n182_0_0j7 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t7
private theorem n182_0_0j8 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t8
private theorem n182_0_0j9 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n182_0_0v (by simp) n182_0_0t9
private theorem n182_0_0j4 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue182_valid endpointValue183_valid endpointPass182_4
private theorem n182_0_0j10 : SpanFeatureComponent (atomOwner ⟨182,by decide⟩) 0 (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) (⟨64009,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue182_valid endpointValue183_valid endpointPass182_10
theorem atomReplay182 : Numerics.SpanFeatureBounds (atomOwner ⟨182,by decide⟩) (atomSpan ⟨182,by decide⟩) (atomLeft ⟨182,by decide⟩) (atomRight ⟨182,by decide⟩) := by
  have hs : atomSpan ⟨182,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨182,by decide⟩ = (⟨1201883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨182,by decide⟩ = (⟨64009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n182_0_0j0
  · exact n182_0_0j1
  · exact n182_0_0j2
  · exact n182_0_0j3
  · exact n182_0_0j4
  · exact n182_0_0j5
  · exact n182_0_0j6
  · exact n182_0_0j7
  · exact n182_0_0j8
  · exact n182_0_0j9
  · exact n182_0_0j10
private theorem n183_0_0j0 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t0
private theorem n183_0_0j1 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t1
private theorem n183_0_0j2 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t2
private theorem n183_0_0j3 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t3
private theorem n183_0_0j5 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t5
private theorem n183_0_0j6 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n183_0_0v (fun _ => activeSpan0) n183_0_0t6
private theorem n183_0_0j7 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t7
private theorem n183_0_0j8 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t8
private theorem n183_0_0j9 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n183_0_0v (by simp) n183_0_0t9
private theorem n183_0_0j4 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue183_valid endpointValue184_valid endpointPass183_4
private theorem n183_0_0j10 : SpanFeatureComponent (atomOwner ⟨183,by decide⟩) 0 (⟨64009,88473600,by decide,by decide⟩ : ℚ) (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue183_valid endpointValue184_valid endpointPass183_10
theorem atomReplay183 : Numerics.SpanFeatureBounds (atomOwner ⟨183,by decide⟩) (atomSpan ⟨183,by decide⟩) (atomLeft ⟨183,by decide⟩) (atomRight ⟨183,by decide⟩) := by
  have hs : atomSpan ⟨183,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨183,by decide⟩ = (⟨64009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨183,by decide⟩ = (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n183_0_0j0
  · exact n183_0_0j1
  · exact n183_0_0j2
  · exact n183_0_0j3
  · exact n183_0_0j4
  · exact n183_0_0j5
  · exact n183_0_0j6
  · exact n183_0_0j7
  · exact n183_0_0j8
  · exact n183_0_0j9
  · exact n183_0_0j10
private theorem n184_0_0j0 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t0
private theorem n184_0_0j1 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t1
private theorem n184_0_0j2 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t2
private theorem n184_0_0j3 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t3
private theorem n184_0_0j5 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t5
private theorem n184_0_0j6 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n184_0_0v (fun _ => activeSpan0) n184_0_0t6
private theorem n184_0_0j7 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t7
private theorem n184_0_0j8 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t8
private theorem n184_0_0j9 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n184_0_0v (by simp) n184_0_0t9
private theorem n184_0_0j4 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue184_valid endpointValue185_valid endpointPass184_4
private theorem n184_0_0j10 : SpanFeatureComponent (atomOwner ⟨184,by decide⟩) 0 (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) (⟨154721,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue184_valid endpointValue185_valid endpointPass184_10
theorem atomReplay184 : Numerics.SpanFeatureBounds (atomOwner ⟨184,by decide⟩) (atomSpan ⟨184,by decide⟩) (atomLeft ⟨184,by decide⟩) (atomRight ⟨184,by decide⟩) := by
  have hs : atomSpan ⟨184,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨184,by decide⟩ = (⟨1323823,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨184,by decide⟩ = (⟨154721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n184_0_0j0
  · exact n184_0_0j1
  · exact n184_0_0j2
  · exact n184_0_0j3
  · exact n184_0_0j4
  · exact n184_0_0j5
  · exact n184_0_0j6
  · exact n184_0_0j7
  · exact n184_0_0j8
  · exact n184_0_0j9
  · exact n184_0_0j10
private theorem n185_0_0j0 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t0
private theorem n185_0_0j1 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t1
private theorem n185_0_0j2 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t2
private theorem n185_0_0j3 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t3
private theorem n185_0_0j5 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t5
private theorem n185_0_0j6 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n185_0_0v (fun _ => activeSpan0) n185_0_0t6
private theorem n185_0_0j7 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t7
private theorem n185_0_0j8 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t8
private theorem n185_0_0j9 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n185_0_0v (by simp) n185_0_0t9
private theorem n185_0_0j4 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue185_valid endpointValue186_valid endpointPass185_4
private theorem n185_0_0j10 : SpanFeatureComponent (atomOwner ⟨185,by decide⟩) 0 (⟨154721,209715200,by decide,by decide⟩ : ℚ) (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue185_valid endpointValue186_valid endpointPass185_10
theorem atomReplay185 : Numerics.SpanFeatureBounds (atomOwner ⟨185,by decide⟩) (atomSpan ⟨185,by decide⟩) (atomLeft ⟨185,by decide⟩) (atomRight ⟨185,by decide⟩) := by
  have hs : atomSpan ⟨185,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨185,by decide⟩ = (⟨154721,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨185,by decide⟩ = (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n185_0_0j0
  · exact n185_0_0j1
  · exact n185_0_0j2
  · exact n185_0_0j3
  · exact n185_0_0j4
  · exact n185_0_0j5
  · exact n185_0_0j6
  · exact n185_0_0j7
  · exact n185_0_0j8
  · exact n185_0_0j9
  · exact n185_0_0j10
private theorem n186_0_0j0 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t0
private theorem n186_0_0j1 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t1
private theorem n186_0_0j2 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t2
private theorem n186_0_0j3 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t3
private theorem n186_0_0j5 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t5
private theorem n186_0_0j6 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n186_0_0v (fun _ => activeSpan0) n186_0_0t6
private theorem n186_0_0j7 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t7
private theorem n186_0_0j8 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t8
private theorem n186_0_0j9 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n186_0_0v (by simp) n186_0_0t9
private theorem n186_0_0j4 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue186_valid endpointValue187_valid endpointPass186_4
private theorem n186_0_0j10 : SpanFeatureComponent (atomOwner ⟨186,by decide⟩) 0 (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) (⟨532369,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue186_valid endpointValue187_valid endpointPass186_10
theorem atomReplay186 : Numerics.SpanFeatureBounds (atomOwner ⟨186,by decide⟩) (atomSpan ⟨186,by decide⟩) (atomLeft ⟨186,by decide⟩) (atomRight ⟨186,by decide⟩) := by
  have hs : atomSpan ⟨186,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨186,by decide⟩ = (⟨6749017,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨186,by decide⟩ = (⟨532369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n186_0_0j0
  · exact n186_0_0j1
  · exact n186_0_0j2
  · exact n186_0_0j3
  · exact n186_0_0j4
  · exact n186_0_0j5
  · exact n186_0_0j6
  · exact n186_0_0j7
  · exact n186_0_0j8
  · exact n186_0_0j9
  · exact n186_0_0j10
private theorem n187_0_0j0 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t0
private theorem n187_0_0j1 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t1
private theorem n187_0_0j2 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t2
private theorem n187_0_0j3 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t3
private theorem n187_0_0j5 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t5
private theorem n187_0_0j6 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n187_0_0v (fun _ => activeSpan0) n187_0_0t6
private theorem n187_0_0j7 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t7
private theorem n187_0_0j8 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t8
private theorem n187_0_0j9 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n187_0_0v (by simp) n187_0_0t9
private theorem n187_0_0j4 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue187_valid endpointValue188_valid endpointPass187_4
private theorem n187_0_0j10 : SpanFeatureComponent (atomOwner ⟨187,by decide⟩) 0 (⟨532369,707788800,by decide,by decide⟩ : ℚ) (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue187_valid endpointValue188_valid endpointPass187_10
theorem atomReplay187 : Numerics.SpanFeatureBounds (atomOwner ⟨187,by decide⟩) (atomSpan ⟨187,by decide⟩) (atomLeft ⟨187,by decide⟩) (atomRight ⟨187,by decide⟩) := by
  have hs : atomSpan ⟨187,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨187,by decide⟩ = (⟨532369,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨187,by decide⟩ = (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n187_0_0j0
  · exact n187_0_0j1
  · exact n187_0_0j2
  · exact n187_0_0j3
  · exact n187_0_0j4
  · exact n187_0_0j5
  · exact n187_0_0j6
  · exact n187_0_0j7
  · exact n187_0_0j8
  · exact n187_0_0j9
  · exact n187_0_0j10
private theorem n188_0_0j0 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t0
private theorem n188_0_0j1 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t1
private theorem n188_0_0j2 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t2
private theorem n188_0_0j3 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t3
private theorem n188_0_0j5 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t5
private theorem n188_0_0j6 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n188_0_0v (fun _ => activeSpan0) n188_0_0t6
private theorem n188_0_0j7 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t7
private theorem n188_0_0j8 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t8
private theorem n188_0_0j9 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n188_0_0v (by simp) n188_0_0t9
private theorem n188_0_0j4 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue188_valid endpointValue189_valid endpointPass188_4
private theorem n188_0_0j10 : SpanFeatureComponent (atomOwner ⟨188,by decide⟩) 0 (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) (⟨173641,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue188_valid endpointValue189_valid endpointPass188_10
theorem atomReplay188 : Numerics.SpanFeatureBounds (atomOwner ⟨188,by decide⟩) (atomSpan ⟨188,by decide⟩) (atomLeft ⟨188,by decide⟩) (atomRight ⟨188,by decide⟩) := by
  have hs : atomSpan ⟨188,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨188,by decide⟩ = (⟨1274049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨188,by decide⟩ = (⟨173641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n188_0_0j0
  · exact n188_0_0j1
  · exact n188_0_0j2
  · exact n188_0_0j3
  · exact n188_0_0j4
  · exact n188_0_0j5
  · exact n188_0_0j6
  · exact n188_0_0j7
  · exact n188_0_0j8
  · exact n188_0_0j9
  · exact n188_0_0j10
private theorem n189_0_0j0 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t0
private theorem n189_0_0j1 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t1
private theorem n189_0_0j2 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t2
private theorem n189_0_0j3 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t3
private theorem n189_0_0j5 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t5
private theorem n189_0_0j6 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n189_0_0v (fun _ => activeSpan0) n189_0_0t6
private theorem n189_0_0j7 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t7
private theorem n189_0_0j8 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t8
private theorem n189_0_0j9 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n189_0_0v (by simp) n189_0_0t9
private theorem n189_0_0j4 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue189_valid endpointValue190_valid endpointPass189_4
private theorem n189_0_0j10 : SpanFeatureComponent (atomOwner ⟨189,by decide⟩) 0 (⟨173641,226492416,by decide,by decide⟩ : ℚ) (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue189_valid endpointValue190_valid endpointPass189_10
theorem atomReplay189 : Numerics.SpanFeatureBounds (atomOwner ⟨189,by decide⟩) (atomSpan ⟨189,by decide⟩) (atomLeft ⟨189,by decide⟩) (atomRight ⟨189,by decide⟩) := by
  have hs : atomSpan ⟨189,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨189,by decide⟩ = (⟨173641,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨189,by decide⟩ = (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n189_0_0j0
  · exact n189_0_0j1
  · exact n189_0_0j2
  · exact n189_0_0j3
  · exact n189_0_0j4
  · exact n189_0_0j5
  · exact n189_0_0j6
  · exact n189_0_0j7
  · exact n189_0_0j8
  · exact n189_0_0j9
  · exact n189_0_0j10
private theorem n190_0_0j0 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t0
private theorem n190_0_0j1 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t1
private theorem n190_0_0j2 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t2
private theorem n190_0_0j3 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t3
private theorem n190_0_0j5 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t5
private theorem n190_0_0j6 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n190_0_0v (fun _ => activeSpan0) n190_0_0t6
private theorem n190_0_0j7 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t7
private theorem n190_0_0j8 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t8
private theorem n190_0_0j9 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n190_0_0v (by simp) n190_0_0t9
private theorem n190_0_0j4 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue190_valid endpointValue191_valid endpointPass190_4
private theorem n190_0_0j10 : SpanFeatureComponent (atomOwner ⟨190,by decide⟩) 0 (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) (⟨1,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue190_valid endpointValue191_valid endpointPass190_10
theorem atomReplay190 : Numerics.SpanFeatureBounds (atomOwner ⟨190,by decide⟩) (atomSpan ⟨190,by decide⟩) (atomLeft ⟨190,by decide⟩) (atomRight ⟨190,by decide⟩) := by
  have hs : atomSpan ⟨190,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨190,by decide⟩ = (⟨35058241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨190,by decide⟩ = (⟨1,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n190_0_0j0
  · exact n190_0_0j1
  · exact n190_0_0j2
  · exact n190_0_0j3
  · exact n190_0_0j4
  · exact n190_0_0j5
  · exact n190_0_0j6
  · exact n190_0_0j7
  · exact n190_0_0j8
  · exact n190_0_0j9
  · exact n190_0_0j10
private theorem n191_0_0j0 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t0
private theorem n191_0_0j1 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t1
private theorem n191_0_0j2 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t2
private theorem n191_0_0j3 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t3
private theorem n191_0_0j5 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t5
private theorem n191_0_0j6 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n191_0_0v (fun _ => activeSpan0) n191_0_0t6
private theorem n191_0_0j7 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t7
private theorem n191_0_0j8 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t8
private theorem n191_0_0j9 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n191_0_0v (by simp) n191_0_0t9
private theorem n191_0_0j4 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion5.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue191_valid endpointValue192_valid endpointPass191_4
private theorem n191_0_0j10 : SpanFeatureComponent (atomOwner ⟨191,by decide⟩) 0 (⟨1,1280,by decide,by decide⟩ : ℚ) (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion226.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue191_valid endpointValue192_valid endpointPass191_10
theorem atomReplay191 : Numerics.SpanFeatureBounds (atomOwner ⟨191,by decide⟩) (atomSpan ⟨191,by decide⟩) (atomLeft ⟨191,by decide⟩) (atomRight ⟨191,by decide⟩) := by
  have hs : atomSpan ⟨191,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨191,by decide⟩ = (⟨1,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨191,by decide⟩ = (⟨35721791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n191_0_0j0
  · exact n191_0_0j1
  · exact n191_0_0j2
  · exact n191_0_0j3
  · exact n191_0_0j4
  · exact n191_0_0j5
  · exact n191_0_0j6
  · exact n191_0_0j7
  · exact n191_0_0j8
  · exact n191_0_0j9
  · exact n191_0_0j10

theorem replayPart5 : CoversIndices AtomReplayed 160 192 := by
  refine coversIndices_of_fin (P := AtomReplayed) 160 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay160
  · intro h
    exact atomReplay161
  · intro h
    exact atomReplay162
  · intro h
    exact atomReplay163
  · intro h
    exact atomReplay164
  · intro h
    exact atomReplay165
  · intro h
    exact atomReplay166
  · intro h
    exact atomReplay167
  · intro h
    exact atomReplay168
  · intro h
    exact atomReplay169
  · intro h
    exact atomReplay170
  · intro h
    exact atomReplay171
  · intro h
    exact atomReplay172
  · intro h
    exact atomReplay173
  · intro h
    exact atomReplay174
  · intro h
    exact atomReplay175
  · intro h
    exact atomReplay176
  · intro h
    exact atomReplay177
  · intro h
    exact atomReplay178
  · intro h
    exact atomReplay179
  · intro h
    exact atomReplay180
  · intro h
    exact atomReplay181
  · intro h
    exact atomReplay182
  · intro h
    exact atomReplay183
  · intro h
    exact atomReplay184
  · intro h
    exact atomReplay185
  · intro h
    exact atomReplay186
  · intro h
    exact atomReplay187
  · intro h
    exact atomReplay188
  · intro h
    exact atomReplay189
  · intro h
    exact atomReplay190
  · intro h
    exact atomReplay191
end Frankl.CertificateFeature
