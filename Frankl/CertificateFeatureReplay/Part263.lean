import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part263
import Frankl.CertificateFeatureReplay.Part261
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8416_0_0j0 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t0
private theorem n8416_0_0j1 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t1
private theorem n8416_0_0j2 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t2
private theorem n8416_0_0j3 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t3
private theorem n8416_0_0j5 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t5
private theorem n8416_0_0j6 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8416_0_0v (fun _ => activeSpan133) n8416_0_0t6
private theorem n8416_0_0j7 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t7
private theorem n8416_0_0j8 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t8
private theorem n8416_0_0j9 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8416_0_0v (by simp) n8416_0_0t9
private theorem n8416_0_0j4 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8416_valid endpointValue8417_valid endpointPass8416_4
private theorem n8416_0_0j10 : SpanFeatureComponent (atomOwner ⟨8416,by decide⟩) 133 (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8416_valid endpointValue8417_valid endpointPass8416_10
theorem atomReplay8416 : Numerics.SpanFeatureBounds (atomOwner ⟨8416,by decide⟩) (atomSpan ⟨8416,by decide⟩) (atomLeft ⟨8416,by decide⟩) (atomRight ⟨8416,by decide⟩) := by
  have hs : atomSpan ⟨8416,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8416,by decide⟩ = (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8416,by decide⟩ = (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8416_0_0j0
  · exact n8416_0_0j1
  · exact n8416_0_0j2
  · exact n8416_0_0j3
  · exact n8416_0_0j4
  · exact n8416_0_0j5
  · exact n8416_0_0j6
  · exact n8416_0_0j7
  · exact n8416_0_0j8
  · exact n8416_0_0j9
  · exact n8416_0_0j10
private theorem n8417_0_0j0 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t0
private theorem n8417_0_0j1 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t1
private theorem n8417_0_0j2 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t2
private theorem n8417_0_0j3 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t3
private theorem n8417_0_0j5 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t5
private theorem n8417_0_0j6 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8417_0_0v (fun _ => activeSpan133) n8417_0_0t6
private theorem n8417_0_0j7 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t7
private theorem n8417_0_0j8 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t8
private theorem n8417_0_0j9 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8417_0_0v (by simp) n8417_0_0t9
private theorem n8417_0_0j4 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8417_valid endpointValue8418_valid endpointPass8417_4
private theorem n8417_0_0j10 : SpanFeatureComponent (atomOwner ⟨8417,by decide⟩) 133 (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8417_valid endpointValue8418_valid endpointPass8417_10
theorem atomReplay8417 : Numerics.SpanFeatureBounds (atomOwner ⟨8417,by decide⟩) (atomSpan ⟨8417,by decide⟩) (atomLeft ⟨8417,by decide⟩) (atomRight ⟨8417,by decide⟩) := by
  have hs : atomSpan ⟨8417,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8417,by decide⟩ = (⟨3788199541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8417,by decide⟩ = (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8417_0_0j0
  · exact n8417_0_0j1
  · exact n8417_0_0j2
  · exact n8417_0_0j3
  · exact n8417_0_0j4
  · exact n8417_0_0j5
  · exact n8417_0_0j6
  · exact n8417_0_0j7
  · exact n8417_0_0j8
  · exact n8417_0_0j9
  · exact n8417_0_0j10
private theorem n8418_0_0j0 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t0
private theorem n8418_0_0j1 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t1
private theorem n8418_0_0j2 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t2
private theorem n8418_0_0j3 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t3
private theorem n8418_0_0j5 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t5
private theorem n8418_0_0j6 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8418_0_0v (fun _ => activeSpan133) n8418_0_0t6
private theorem n8418_0_0j7 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t7
private theorem n8418_0_0j8 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t8
private theorem n8418_0_0j9 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8418_0_0v (by simp) n8418_0_0t9
private theorem n8418_0_0j4 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8418_valid endpointValue8419_valid endpointPass8418_4
private theorem n8418_0_0j10 : SpanFeatureComponent (atomOwner ⟨8418,by decide⟩) 133 (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) (⟨2192297,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8418_valid endpointValue8419_valid endpointPass8418_10
theorem atomReplay8418 : Numerics.SpanFeatureBounds (atomOwner ⟨8418,by decide⟩) (atomSpan ⟨8418,by decide⟩) (atomLeft ⟨8418,by decide⟩) (atomRight ⟨8418,by decide⟩) := by
  have hs : atomSpan ⟨8418,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8418,by decide⟩ = (⟨30305955529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8418,by decide⟩ = (⟨2192297,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8418_0_0j0
  · exact n8418_0_0j1
  · exact n8418_0_0j2
  · exact n8418_0_0j3
  · exact n8418_0_0j4
  · exact n8418_0_0j5
  · exact n8418_0_0j6
  · exact n8418_0_0j7
  · exact n8418_0_0j8
  · exact n8418_0_0j9
  · exact n8418_0_0j10
private theorem n8419_0_0j0 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t0
private theorem n8419_0_0j1 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t1
private theorem n8419_0_0j2 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t2
private theorem n8419_0_0j3 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t3
private theorem n8419_0_0j5 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t5
private theorem n8419_0_0j6 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8419_0_0v (fun _ => activeSpan133) n8419_0_0t6
private theorem n8419_0_0j7 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t7
private theorem n8419_0_0j8 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t8
private theorem n8419_0_0j9 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8419_0_0v (by simp) n8419_0_0t9
private theorem n8419_0_0j4 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8419_valid endpointValue8420_valid endpointPass8419_4
private theorem n8419_0_0j10 : SpanFeatureComponent (atomOwner ⟨8419,by decide⟩) 133 (⟨2192297,3276800,by decide,by decide⟩ : ℚ) (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8419_valid endpointValue8420_valid endpointPass8419_10
theorem atomReplay8419 : Numerics.SpanFeatureBounds (atomOwner ⟨8419,by decide⟩) (atomSpan ⟨8419,by decide⟩) (atomLeft ⟨8419,by decide⟩) (atomRight ⟨8419,by decide⟩) := by
  have hs : atomSpan ⟨8419,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8419,by decide⟩ = (⟨2192297,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8419,by decide⟩ = (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8419_0_0j0
  · exact n8419_0_0j1
  · exact n8419_0_0j2
  · exact n8419_0_0j3
  · exact n8419_0_0j4
  · exact n8419_0_0j5
  · exact n8419_0_0j6
  · exact n8419_0_0j7
  · exact n8419_0_0j8
  · exact n8419_0_0j9
  · exact n8419_0_0j10
private theorem n8420_0_0j0 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t0
private theorem n8420_0_0j1 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t1
private theorem n8420_0_0j2 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t2
private theorem n8420_0_0j3 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t3
private theorem n8420_0_0j5 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t5
private theorem n8420_0_0j6 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8420_0_0v (fun _ => activeSpan133) n8420_0_0t6
private theorem n8420_0_0j7 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t7
private theorem n8420_0_0j8 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t8
private theorem n8420_0_0j9 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8420_0_0v (by simp) n8420_0_0t9
private theorem n8420_0_0j4 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8420_valid endpointValue8421_valid endpointPass8420_4
private theorem n8420_0_0j10 : SpanFeatureComponent (atomOwner ⟨8420,by decide⟩) 133 (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8420_valid endpointValue8421_valid endpointPass8420_10
theorem atomReplay8420 : Numerics.SpanFeatureBounds (atomOwner ⟨8420,by decide⟩) (atomSpan ⟨8420,by decide⟩) (atomLeft ⟨8420,by decide⟩) (atomRight ⟨8420,by decide⟩) := by
  have hs : atomSpan ⟨8420,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8420,by decide⟩ = (⟨30306670919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8420,by decide⟩ = (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8420_0_0j0
  · exact n8420_0_0j1
  · exact n8420_0_0j2
  · exact n8420_0_0j3
  · exact n8420_0_0j4
  · exact n8420_0_0j5
  · exact n8420_0_0j6
  · exact n8420_0_0j7
  · exact n8420_0_0j8
  · exact n8420_0_0j9
  · exact n8420_0_0j10
private theorem n8421_0_0j0 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t0
private theorem n8421_0_0j1 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t1
private theorem n8421_0_0j2 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t2
private theorem n8421_0_0j3 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t3
private theorem n8421_0_0j5 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t5
private theorem n8421_0_0j6 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8421_0_0v (fun _ => activeSpan133) n8421_0_0t6
private theorem n8421_0_0j7 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t7
private theorem n8421_0_0j8 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t8
private theorem n8421_0_0j9 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8421_0_0v (by simp) n8421_0_0t9
private theorem n8421_0_0j4 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8421_valid endpointValue8422_valid endpointPass8421_4
private theorem n8421_0_0j10 : SpanFeatureComponent (atomOwner ⟨8421,by decide⟩) 133 (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8421_valid endpointValue8422_valid endpointPass8421_10
theorem atomReplay8421 : Numerics.SpanFeatureBounds (atomOwner ⟨8421,by decide⟩) (atomSpan ⟨8421,by decide⟩) (atomLeft ⟨8421,by decide⟩) (atomRight ⟨8421,by decide⟩) := by
  have hs : atomSpan ⟨8421,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8421,by decide⟩ = (⟨3788378387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8421,by decide⟩ = (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8421_0_0j0
  · exact n8421_0_0j1
  · exact n8421_0_0j2
  · exact n8421_0_0j3
  · exact n8421_0_0j4
  · exact n8421_0_0j5
  · exact n8421_0_0j6
  · exact n8421_0_0j7
  · exact n8421_0_0j8
  · exact n8421_0_0j9
  · exact n8421_0_0j10
private theorem n8422_0_0j0 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t0
private theorem n8422_0_0j1 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t1
private theorem n8422_0_0j2 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t2
private theorem n8422_0_0j3 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t3
private theorem n8422_0_0j5 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t5
private theorem n8422_0_0j6 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8422_0_0v (fun _ => activeSpan133) n8422_0_0t6
private theorem n8422_0_0j7 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t7
private theorem n8422_0_0j8 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t8
private theorem n8422_0_0j9 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8422_0_0v (by simp) n8422_0_0t9
private theorem n8422_0_0j4 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8422_valid endpointValue8423_valid endpointPass8422_4
private theorem n8422_0_0j10 : SpanFeatureComponent (atomOwner ⟨8422,by decide⟩) 133 (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) (⟨473558381,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8422_valid endpointValue8423_valid endpointPass8422_10
theorem atomReplay8422 : Numerics.SpanFeatureBounds (atomOwner ⟨8422,by decide⟩) (atomSpan ⟨8422,by decide⟩) (atomLeft ⟨8422,by decide⟩) (atomRight ⟨8422,by decide⟩) := by
  have hs : atomSpan ⟨8422,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8422,by decide⟩ = (⟨1122495639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8422,by decide⟩ = (⟨473558381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8422_0_0j0
  · exact n8422_0_0j1
  · exact n8422_0_0j2
  · exact n8422_0_0j3
  · exact n8422_0_0j4
  · exact n8422_0_0j5
  · exact n8422_0_0j6
  · exact n8422_0_0j7
  · exact n8422_0_0j8
  · exact n8422_0_0j9
  · exact n8422_0_0j10
private theorem n8423_0_0j0 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t0
private theorem n8423_0_0j1 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t1
private theorem n8423_0_0j2 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t2
private theorem n8423_0_0j3 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t3
private theorem n8423_0_0j5 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t5
private theorem n8423_0_0j6 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8423_0_0v (fun _ => activeSpan133) n8423_0_0t6
private theorem n8423_0_0j7 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t7
private theorem n8423_0_0j8 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t8
private theorem n8423_0_0j9 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8423_0_0v (by simp) n8423_0_0t9
private theorem n8423_0_0j4 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8423_valid endpointValue8424_valid endpointPass8423_4
private theorem n8423_0_0j10 : SpanFeatureComponent (atomOwner ⟨8423,by decide⟩) 133 (⟨473558381,707788800,by decide,by decide⟩ : ℚ) (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8423_valid endpointValue8424_valid endpointPass8423_10
theorem atomReplay8423 : Numerics.SpanFeatureBounds (atomOwner ⟨8423,by decide⟩) (atomSpan ⟨8423,by decide⟩) (atomLeft ⟨8423,by decide⟩) (atomRight ⟨8423,by decide⟩) := by
  have hs : atomSpan ⟨8423,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8423,by decide⟩ = (⟨473558381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8423,by decide⟩ = (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8423_0_0j0
  · exact n8423_0_0j1
  · exact n8423_0_0j2
  · exact n8423_0_0j3
  · exact n8423_0_0j4
  · exact n8423_0_0j5
  · exact n8423_0_0j6
  · exact n8423_0_0j7
  · exact n8423_0_0j8
  · exact n8423_0_0j9
  · exact n8423_0_0j10
private theorem n8424_0_0j0 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t0
private theorem n8424_0_0j1 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t1
private theorem n8424_0_0j2 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t2
private theorem n8424_0_0j3 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t3
private theorem n8424_0_0j5 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t5
private theorem n8424_0_0j6 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8424_0_0v (fun _ => activeSpan133) n8424_0_0t6
private theorem n8424_0_0j7 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t7
private theorem n8424_0_0j8 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t8
private theorem n8424_0_0j9 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8424_0_0v (by simp) n8424_0_0t9
private theorem n8424_0_0j4 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8424_valid endpointValue8425_valid endpointPass8424_4
private theorem n8424_0_0j10 : SpanFeatureComponent (atomOwner ⟨8424,by decide⟩) 133 (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) (⟨140316859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8424_valid endpointValue8425_valid endpointPass8424_10
theorem atomReplay8424 : Numerics.SpanFeatureBounds (atomOwner ⟨8424,by decide⟩) (atomSpan ⟨8424,by decide⟩) (atomLeft ⟨8424,by decide⟩) (atomRight ⟨8424,by decide⟩) := by
  have hs : atomSpan ⟨8424,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8424,by decide⟩ = (⟨30308089483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8424,by decide⟩ = (⟨140316859,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8424_0_0j0
  · exact n8424_0_0j1
  · exact n8424_0_0j2
  · exact n8424_0_0j3
  · exact n8424_0_0j4
  · exact n8424_0_0j5
  · exact n8424_0_0j6
  · exact n8424_0_0j7
  · exact n8424_0_0j8
  · exact n8424_0_0j9
  · exact n8424_0_0j10
private theorem n8425_0_0j0 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t0
private theorem n8425_0_0j1 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t1
private theorem n8425_0_0j2 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t2
private theorem n8425_0_0j3 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t3
private theorem n8425_0_0j5 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t5
private theorem n8425_0_0j6 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8425_0_0v (fun _ => activeSpan133) n8425_0_0t6
private theorem n8425_0_0j7 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t7
private theorem n8425_0_0j8 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t8
private theorem n8425_0_0j9 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8425_0_0v (by simp) n8425_0_0t9
private theorem n8425_0_0j4 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8425_valid endpointValue8426_valid endpointPass8425_4
private theorem n8425_0_0j10 : SpanFeatureComponent (atomOwner ⟨8425,by decide⟩) 133 (⟨140316859,209715200,by decide,by decide⟩ : ℚ) (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8425_valid endpointValue8426_valid endpointPass8425_10
theorem atomReplay8425 : Numerics.SpanFeatureBounds (atomOwner ⟨8425,by decide⟩) (atomSpan ⟨8425,by decide⟩) (atomLeft ⟨8425,by decide⟩) (atomRight ⟨8425,by decide⟩) := by
  have hs : atomSpan ⟨8425,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8425,by decide⟩ = (⟨140316859,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8425,by decide⟩ = (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8425_0_0j0
  · exact n8425_0_0j1
  · exact n8425_0_0j2
  · exact n8425_0_0j3
  · exact n8425_0_0j4
  · exact n8425_0_0j5
  · exact n8425_0_0j6
  · exact n8425_0_0j7
  · exact n8425_0_0j8
  · exact n8425_0_0j9
  · exact n8425_0_0j10
private theorem n8426_0_0j0 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t0
private theorem n8426_0_0j1 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t1
private theorem n8426_0_0j2 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t2
private theorem n8426_0_0j3 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t3
private theorem n8426_0_0j5 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t5
private theorem n8426_0_0j6 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8426_0_0v (fun _ => activeSpan133) n8426_0_0t6
private theorem n8426_0_0j7 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t7
private theorem n8426_0_0j8 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t8
private theorem n8426_0_0j9 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8426_0_0v (by simp) n8426_0_0t9
private theorem n8426_0_0j4 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8426_valid endpointValue8427_valid endpointPass8426_4
private theorem n8426_0_0j10 : SpanFeatureComponent (atomOwner ⟨8426,by decide⟩) 133 (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) (⟨7399693,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8426_valid endpointValue8427_valid endpointPass8426_10
theorem atomReplay8426 : Numerics.SpanFeatureBounds (atomOwner ⟨8426,by decide⟩) (atomSpan ⟨8426,by decide⟩) (atomLeft ⟨8426,by decide⟩) (atomRight ⟨8426,by decide⟩) := by
  have hs : atomSpan ⟨8426,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8426,by decide⟩ = (⟨30308792561,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8426,by decide⟩ = (⟨7399693,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8426_0_0j0
  · exact n8426_0_0j1
  · exact n8426_0_0j2
  · exact n8426_0_0j3
  · exact n8426_0_0j4
  · exact n8426_0_0j5
  · exact n8426_0_0j6
  · exact n8426_0_0j7
  · exact n8426_0_0j8
  · exact n8426_0_0j9
  · exact n8426_0_0j10
private theorem n8427_0_0j0 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t0
private theorem n8427_0_0j1 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t1
private theorem n8427_0_0j2 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t2
private theorem n8427_0_0j3 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t3
private theorem n8427_0_0j5 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t5
private theorem n8427_0_0j6 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8427_0_0v (fun _ => activeSpan133) n8427_0_0t6
private theorem n8427_0_0j7 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t7
private theorem n8427_0_0j8 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t8
private theorem n8427_0_0j9 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8427_0_0v (by simp) n8427_0_0t9
private theorem n8427_0_0j4 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8427_valid endpointValue8428_valid endpointPass8427_4
private theorem n8427_0_0j10 : SpanFeatureComponent (atomOwner ⟨8427,by decide⟩) 133 (⟨7399693,11059200,by decide,by decide⟩ : ℚ) (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8427_valid endpointValue8428_valid endpointPass8427_10
theorem atomReplay8427 : Numerics.SpanFeatureBounds (atomOwner ⟨8427,by decide⟩) (atomSpan ⟨8427,by decide⟩) (atomLeft ⟨8427,by decide⟩) (atomRight ⟨8427,by decide⟩) := by
  have hs : atomSpan ⟨8427,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8427,by decide⟩ = (⟨7399693,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8427,by decide⟩ = (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8427_0_0j0
  · exact n8427_0_0j1
  · exact n8427_0_0j2
  · exact n8427_0_0j3
  · exact n8427_0_0j4
  · exact n8427_0_0j5
  · exact n8427_0_0j6
  · exact n8427_0_0j7
  · exact n8427_0_0j8
  · exact n8427_0_0j9
  · exact n8427_0_0j10
private theorem n8428_0_0j0 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t0
private theorem n8428_0_0j1 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t1
private theorem n8428_0_0j2 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t2
private theorem n8428_0_0j3 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t3
private theorem n8428_0_0j5 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t5
private theorem n8428_0_0j6 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8428_0_0v (fun _ => activeSpan133) n8428_0_0t6
private theorem n8428_0_0j7 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t7
private theorem n8428_0_0j8 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t8
private theorem n8428_0_0j9 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8428_0_0v (by simp) n8428_0_0t9
private theorem n8428_0_0j4 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8428_valid endpointValue8429_valid endpointPass8428_4
private theorem n8428_0_0j10 : SpanFeatureComponent (atomOwner ⟨8428,by decide⟩) 133 (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8428_valid endpointValue8429_valid endpointPass8428_10
theorem atomReplay8428 : Numerics.SpanFeatureBounds (atomOwner ⟨8428,by decide⟩) (atomSpan ⟨8428,by decide⟩) (atomLeft ⟨8428,by decide⟩) (atomRight ⟨8428,by decide⟩) := by
  have hs : atomSpan ⟨8428,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8428,by decide⟩ = (⟨1122573757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8428,by decide⟩ = (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8428_0_0j0
  · exact n8428_0_0j1
  · exact n8428_0_0j2
  · exact n8428_0_0j3
  · exact n8428_0_0j4
  · exact n8428_0_0j5
  · exact n8428_0_0j6
  · exact n8428_0_0j7
  · exact n8428_0_0j8
  · exact n8428_0_0j9
  · exact n8428_0_0j10
private theorem n8429_0_0j0 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t0
private theorem n8429_0_0j1 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t1
private theorem n8429_0_0j2 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t2
private theorem n8429_0_0j3 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t3
private theorem n8429_0_0j5 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t5
private theorem n8429_0_0j6 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8429_0_0v (fun _ => activeSpan133) n8429_0_0t6
private theorem n8429_0_0j7 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t7
private theorem n8429_0_0j8 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t8
private theorem n8429_0_0j9 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8429_0_0v (by simp) n8429_0_0t9
private theorem n8429_0_0j4 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8429_valid endpointValue8430_valid endpointPass8429_4
private theorem n8429_0_0j10 : SpanFeatureComponent (atomOwner ⟨8429,by decide⟩) 133 (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8429_valid endpointValue8430_valid endpointPass8429_10
theorem atomReplay8429 : Numerics.SpanFeatureBounds (atomOwner ⟨8429,by decide⟩) (atomSpan ⟨8429,by decide⟩) (atomLeft ⟨8429,by decide⟩) (atomRight ⟨8429,by decide⟩) := by
  have hs : atomSpan ⟨8429,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8429,by decide⟩ = (⟨3788729911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8429,by decide⟩ = (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8429_0_0j0
  · exact n8429_0_0j1
  · exact n8429_0_0j2
  · exact n8429_0_0j3
  · exact n8429_0_0j4
  · exact n8429_0_0j5
  · exact n8429_0_0j6
  · exact n8429_0_0j7
  · exact n8429_0_0j8
  · exact n8429_0_0j9
  · exact n8429_0_0j10
private theorem n8430_0_0j0 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t0
private theorem n8430_0_0j1 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t1
private theorem n8430_0_0j2 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t2
private theorem n8430_0_0j3 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t3
private theorem n8430_0_0j5 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t5
private theorem n8430_0_0j6 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8430_0_0v (fun _ => activeSpan133) n8430_0_0t6
private theorem n8430_0_0j7 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t7
private theorem n8430_0_0j8 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t8
private theorem n8430_0_0j9 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8430_0_0v (by simp) n8430_0_0t9
private theorem n8430_0_0j4 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8430_valid endpointValue8431_valid endpointPass8430_4
private theorem n8430_0_0j10 : SpanFeatureComponent (atomOwner ⟨8430,by decide⟩) 133 (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) (⟨17540817,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8430_valid endpointValue8431_valid endpointPass8430_10
theorem atomReplay8430 : Numerics.SpanFeatureBounds (atomOwner ⟨8430,by decide⟩) (atomSpan ⟨8430,by decide⟩) (atomLeft ⟨8430,by decide⟩) (atomRight ⟨8430,by decide⟩) := by
  have hs : atomSpan ⟨8430,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8430,by decide⟩ = (⟨30310186069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8430,by decide⟩ = (⟨17540817,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8430_0_0j0
  · exact n8430_0_0j1
  · exact n8430_0_0j2
  · exact n8430_0_0j3
  · exact n8430_0_0j4
  · exact n8430_0_0j5
  · exact n8430_0_0j6
  · exact n8430_0_0j7
  · exact n8430_0_0j8
  · exact n8430_0_0j9
  · exact n8430_0_0j10
private theorem n8431_0_0j0 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t0
private theorem n8431_0_0j1 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t1
private theorem n8431_0_0j2 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t2
private theorem n8431_0_0j3 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t3
private theorem n8431_0_0j5 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t5
private theorem n8431_0_0j6 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8431_0_0v (fun _ => activeSpan133) n8431_0_0t6
private theorem n8431_0_0j7 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t7
private theorem n8431_0_0j8 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t8
private theorem n8431_0_0j9 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8431_0_0v (by simp) n8431_0_0t9
private theorem n8431_0_0j4 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8431_valid endpointValue8432_valid endpointPass8431_4
private theorem n8431_0_0j10 : SpanFeatureComponent (atomOwner ⟨8431,by decide⟩) 133 (⟨17540817,26214400,by decide,by decide⟩ : ℚ) (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8431_valid endpointValue8432_valid endpointPass8431_10
theorem atomReplay8431 : Numerics.SpanFeatureBounds (atomOwner ⟨8431,by decide⟩) (atomSpan ⟨8431,by decide⟩) (atomLeft ⟨8431,by decide⟩) (atomRight ⟨8431,by decide⟩) := by
  have hs : atomSpan ⟨8431,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8431,by decide⟩ = (⟨17540817,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8431,by decide⟩ = (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8431_0_0j0
  · exact n8431_0_0j1
  · exact n8431_0_0j2
  · exact n8431_0_0j3
  · exact n8431_0_0j4
  · exact n8431_0_0j5
  · exact n8431_0_0j6
  · exact n8431_0_0j7
  · exact n8431_0_0j8
  · exact n8431_0_0j9
  · exact n8431_0_0j10
private theorem n8432_0_0j0 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t0
private theorem n8432_0_0j1 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t1
private theorem n8432_0_0j2 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t2
private theorem n8432_0_0j3 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t3
private theorem n8432_0_0j5 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t5
private theorem n8432_0_0j6 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8432_0_0v (fun _ => activeSpan133) n8432_0_0t6
private theorem n8432_0_0j7 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t7
private theorem n8432_0_0j8 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t8
private theorem n8432_0_0j9 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8432_0_0v (by simp) n8432_0_0t9
private theorem n8432_0_0j4 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8432_valid endpointValue8433_valid endpointPass8432_4
private theorem n8432_0_0j10 : SpanFeatureComponent (atomOwner ⟨8432,by decide⟩) 133 (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8432_valid endpointValue8433_valid endpointPass8432_10
theorem atomReplay8432 : Numerics.SpanFeatureBounds (atomOwner ⟨8432,by decide⟩) (atomSpan ⟨8432,by decide⟩) (atomLeft ⟨8432,by decide⟩) (atomRight ⟨8432,by decide⟩) := by
  have hs : atomSpan ⟨8432,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8432,by decide⟩ = (⟨30310876403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8432,by decide⟩ = (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8432_0_0j0
  · exact n8432_0_0j1
  · exact n8432_0_0j2
  · exact n8432_0_0j3
  · exact n8432_0_0j4
  · exact n8432_0_0j5
  · exact n8432_0_0j6
  · exact n8432_0_0j7
  · exact n8432_0_0j8
  · exact n8432_0_0j9
  · exact n8432_0_0j10
private theorem n8433_0_0j0 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t0
private theorem n8433_0_0j1 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t1
private theorem n8433_0_0j2 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t2
private theorem n8433_0_0j3 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t3
private theorem n8433_0_0j5 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t5
private theorem n8433_0_0j6 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8433_0_0v (fun _ => activeSpan133) n8433_0_0t6
private theorem n8433_0_0j7 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t7
private theorem n8433_0_0j8 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t8
private theorem n8433_0_0j9 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8433_0_0v (by simp) n8433_0_0t9
private theorem n8433_0_0j4 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8433_valid endpointValue8434_valid endpointPass8433_4
private theorem n8433_0_0j10 : SpanFeatureComponent (atomOwner ⟨8433,by decide⟩) 133 (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8433_valid endpointValue8434_valid endpointPass8433_10
theorem atomReplay8433 : Numerics.SpanFeatureBounds (atomOwner ⟨8433,by decide⟩) (atomSpan ⟨8433,by decide⟩) (atomLeft ⟨8433,by decide⟩) (atomRight ⟨8433,by decide⟩) := by
  have hs : atomSpan ⟨8433,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8433,by decide⟩ = (⟨3788902493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8433,by decide⟩ = (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8433_0_0j0
  · exact n8433_0_0j1
  · exact n8433_0_0j2
  · exact n8433_0_0j3
  · exact n8433_0_0j4
  · exact n8433_0_0j5
  · exact n8433_0_0j6
  · exact n8433_0_0j7
  · exact n8433_0_0j8
  · exact n8433_0_0j9
  · exact n8433_0_0j10
private theorem n8434_0_0j0 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t0
private theorem n8434_0_0j1 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t1
private theorem n8434_0_0j2 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t2
private theorem n8434_0_0j3 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t3
private theorem n8434_0_0j5 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t5
private theorem n8434_0_0j6 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8434_0_0v (fun _ => activeSpan133) n8434_0_0t6
private theorem n8434_0_0j7 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t7
private theorem n8434_0_0j8 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t8
private theorem n8434_0_0j9 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8434_0_0v (by simp) n8434_0_0t9
private theorem n8434_0_0j4 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8434_valid endpointValue8435_valid endpointPass8434_4
private theorem n8434_0_0j10 : SpanFeatureComponent (atomOwner ⟨8434,by decide⟩) 133 (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) (⟨59202937,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8434_valid endpointValue8435_valid endpointPass8434_10
theorem atomReplay8434 : Numerics.SpanFeatureBounds (atomOwner ⟨8434,by decide⟩) (atomSpan ⟨8434,by decide⟩) (atomLeft ⟨8434,by decide⟩) (atomRight ⟨8434,by decide⟩) := by
  have hs : atomSpan ⟨8434,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8434,by decide⟩ = (⟨1122650459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8434,by decide⟩ = (⟨59202937,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8434_0_0j0
  · exact n8434_0_0j1
  · exact n8434_0_0j2
  · exact n8434_0_0j3
  · exact n8434_0_0j4
  · exact n8434_0_0j5
  · exact n8434_0_0j6
  · exact n8434_0_0j7
  · exact n8434_0_0j8
  · exact n8434_0_0j9
  · exact n8434_0_0j10
private theorem n8435_0_0j0 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t0
private theorem n8435_0_0j1 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t1
private theorem n8435_0_0j2 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t2
private theorem n8435_0_0j3 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t3
private theorem n8435_0_0j5 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t5
private theorem n8435_0_0j6 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8435_0_0v (fun _ => activeSpan133) n8435_0_0t6
private theorem n8435_0_0j7 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t7
private theorem n8435_0_0j8 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t8
private theorem n8435_0_0j9 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8435_0_0v (by simp) n8435_0_0t9
private theorem n8435_0_0j4 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8435_valid endpointValue8436_valid endpointPass8435_4
private theorem n8435_0_0j10 : SpanFeatureComponent (atomOwner ⟨8435,by decide⟩) 133 (⟨59202937,88473600,by decide,by decide⟩ : ℚ) (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8435_valid endpointValue8436_valid endpointPass8435_10
theorem atomReplay8435 : Numerics.SpanFeatureBounds (atomOwner ⟨8435,by decide⟩) (atomSpan ⟨8435,by decide⟩) (atomLeft ⟨8435,by decide⟩) (atomRight ⟨8435,by decide⟩) := by
  have hs : atomSpan ⟨8435,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8435,by decide⟩ = (⟨59202937,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8435,by decide⟩ = (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8435_0_0j0
  · exact n8435_0_0j1
  · exact n8435_0_0j2
  · exact n8435_0_0j3
  · exact n8435_0_0j4
  · exact n8435_0_0j5
  · exact n8435_0_0j6
  · exact n8435_0_0j7
  · exact n8435_0_0j8
  · exact n8435_0_0j9
  · exact n8435_0_0j10
private theorem n8436_0_0j0 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t0
private theorem n8436_0_0j1 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t1
private theorem n8436_0_0j2 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t2
private theorem n8436_0_0j3 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t3
private theorem n8436_0_0j5 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t5
private theorem n8436_0_0j6 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8436_0_0v (fun _ => activeSpan133) n8436_0_0t6
private theorem n8436_0_0j7 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t7
private theorem n8436_0_0j8 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t8
private theorem n8436_0_0j9 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8436_0_0v (by simp) n8436_0_0t9
private theorem n8436_0_0j4 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8436_valid endpointValue8437_valid endpointPass8436_4
private theorem n8436_0_0j10 : SpanFeatureComponent (atomOwner ⟨8436,by decide⟩) 133 (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) (⟨140336033,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8436_valid endpointValue8437_valid endpointPass8436_10
theorem atomReplay8436 : Numerics.SpanFeatureBounds (atomOwner ⟨8436,by decide⟩) (atomSpan ⟨8436,by decide⟩) (atomLeft ⟨8436,by decide⟩) (atomRight ⟨8436,by decide⟩) := by
  have hs : atomSpan ⟨8436,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8436,by decide⟩ = (⟨30312243991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8436,by decide⟩ = (⟨140336033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8436_0_0j0
  · exact n8436_0_0j1
  · exact n8436_0_0j2
  · exact n8436_0_0j3
  · exact n8436_0_0j4
  · exact n8436_0_0j5
  · exact n8436_0_0j6
  · exact n8436_0_0j7
  · exact n8436_0_0j8
  · exact n8436_0_0j9
  · exact n8436_0_0j10
private theorem n8437_0_0j0 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t0
private theorem n8437_0_0j1 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t1
private theorem n8437_0_0j2 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t2
private theorem n8437_0_0j3 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t3
private theorem n8437_0_0j5 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t5
private theorem n8437_0_0j6 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8437_0_0v (fun _ => activeSpan133) n8437_0_0t6
private theorem n8437_0_0j7 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t7
private theorem n8437_0_0j8 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t8
private theorem n8437_0_0j9 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8437_0_0v (by simp) n8437_0_0t9
private theorem n8437_0_0j4 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8437_valid endpointValue8438_valid endpointPass8437_4
private theorem n8437_0_0j10 : SpanFeatureComponent (atomOwner ⟨8437,by decide⟩) 133 (⟨140336033,209715200,by decide,by decide⟩ : ℚ) (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8437_valid endpointValue8438_valid endpointPass8437_10
theorem atomReplay8437 : Numerics.SpanFeatureBounds (atomOwner ⟨8437,by decide⟩) (atomSpan ⟨8437,by decide⟩) (atomLeft ⟨8437,by decide⟩) (atomRight ⟨8437,by decide⟩) := by
  have hs : atomSpan ⟨8437,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8437,by decide⟩ = (⟨140336033,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8437,by decide⟩ = (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8437_0_0j0
  · exact n8437_0_0j1
  · exact n8437_0_0j2
  · exact n8437_0_0j3
  · exact n8437_0_0j4
  · exact n8437_0_0j5
  · exact n8437_0_0j6
  · exact n8437_0_0j7
  · exact n8437_0_0j8
  · exact n8437_0_0j9
  · exact n8437_0_0j10
private theorem n8438_0_0j0 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t0
private theorem n8438_0_0j1 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t1
private theorem n8438_0_0j2 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t2
private theorem n8438_0_0j3 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t3
private theorem n8438_0_0j5 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t5
private theorem n8438_0_0j6 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8438_0_0v (fun _ => activeSpan133) n8438_0_0t6
private theorem n8438_0_0j7 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t7
private theorem n8438_0_0j8 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t8
private theorem n8438_0_0j9 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8438_0_0v (by simp) n8438_0_0t9
private theorem n8438_0_0j4 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8438_valid endpointValue8439_valid endpointPass8438_4
private theorem n8438_0_0j10 : SpanFeatureComponent (atomOwner ⟨8438,by decide⟩) 133 (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) (⟨473644657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8438_valid endpointValue8439_valid endpointPass8438_10
theorem atomReplay8438 : Numerics.SpanFeatureBounds (atomOwner ⟨8438,by decide⟩) (atomSpan ⟨8438,by decide⟩) (atomLeft ⟨8438,by decide⟩) (atomRight ⟨8438,by decide⟩) := by
  have hs : atomSpan ⟨8438,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8438,by decide⟩ = (⟨30312921149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8438,by decide⟩ = (⟨473644657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8438_0_0j0
  · exact n8438_0_0j1
  · exact n8438_0_0j2
  · exact n8438_0_0j3
  · exact n8438_0_0j4
  · exact n8438_0_0j5
  · exact n8438_0_0j6
  · exact n8438_0_0j7
  · exact n8438_0_0j8
  · exact n8438_0_0j9
  · exact n8438_0_0j10
private theorem n8439_0_0j0 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t0
private theorem n8439_0_0j1 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t1
private theorem n8439_0_0j2 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t2
private theorem n8439_0_0j3 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t3
private theorem n8439_0_0j5 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t5
private theorem n8439_0_0j6 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8439_0_0v (fun _ => activeSpan133) n8439_0_0t6
private theorem n8439_0_0j7 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t7
private theorem n8439_0_0j8 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t8
private theorem n8439_0_0j9 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8439_0_0v (by simp) n8439_0_0t9
private theorem n8439_0_0j4 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8439_valid endpointValue8440_valid endpointPass8439_4
private theorem n8439_0_0j10 : SpanFeatureComponent (atomOwner ⟨8439,by decide⟩) 133 (⟨473644657,707788800,by decide,by decide⟩ : ℚ) (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8439_valid endpointValue8440_valid endpointPass8439_10
theorem atomReplay8439 : Numerics.SpanFeatureBounds (atomOwner ⟨8439,by decide⟩) (atomSpan ⟨8439,by decide⟩) (atomLeft ⟨8439,by decide⟩) (atomRight ⟨8439,by decide⟩) := by
  have hs : atomSpan ⟨8439,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8439,by decide⟩ = (⟨473644657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8439,by decide⟩ = (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8439_0_0j0
  · exact n8439_0_0j1
  · exact n8439_0_0j2
  · exact n8439_0_0j3
  · exact n8439_0_0j4
  · exact n8439_0_0j5
  · exact n8439_0_0j6
  · exact n8439_0_0j7
  · exact n8439_0_0j8
  · exact n8439_0_0j9
  · exact n8439_0_0j10
private theorem n8440_0_0j0 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t0
private theorem n8440_0_0j1 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t1
private theorem n8440_0_0j2 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t2
private theorem n8440_0_0j3 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t3
private theorem n8440_0_0j5 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t5
private theorem n8440_0_0j6 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8440_0_0v (fun _ => activeSpan133) n8440_0_0t6
private theorem n8440_0_0j7 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t7
private theorem n8440_0_0j8 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t8
private theorem n8440_0_0j9 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8440_0_0v (by simp) n8440_0_0t9
private theorem n8440_0_0j4 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8440_valid endpointValue8441_valid endpointPass8440_4
private theorem n8440_0_0j10 : SpanFeatureComponent (atomOwner ⟨8440,by decide⟩) 133 (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8440_valid endpointValue8441_valid endpointPass8440_10
theorem atomReplay8440 : Numerics.SpanFeatureBounds (atomOwner ⟨8440,by decide⟩) (atomSpan ⟨8440,by decide⟩) (atomLeft ⟨8440,by decide⟩) (atomRight ⟨8440,by decide⟩) := by
  have hs : atomSpan ⟨8440,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8440,by decide⟩ = (⟨1122725697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8440,by decide⟩ = (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8440_0_0j0
  · exact n8440_0_0j1
  · exact n8440_0_0j2
  · exact n8440_0_0j3
  · exact n8440_0_0j4
  · exact n8440_0_0j5
  · exact n8440_0_0j6
  · exact n8440_0_0j7
  · exact n8440_0_0j8
  · exact n8440_0_0j9
  · exact n8440_0_0j10
private theorem n8441_0_0j0 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t0
private theorem n8441_0_0j1 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t1
private theorem n8441_0_0j2 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t2
private theorem n8441_0_0j3 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t3
private theorem n8441_0_0j5 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t5
private theorem n8441_0_0j6 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8441_0_0v (fun _ => activeSpan133) n8441_0_0t6
private theorem n8441_0_0j7 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t7
private theorem n8441_0_0j8 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t8
private theorem n8441_0_0j9 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8441_0_0v (by simp) n8441_0_0t9
private theorem n8441_0_0j4 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8441_valid endpointValue8442_valid endpointPass8441_4
private theorem n8441_0_0j10 : SpanFeatureComponent (atomOwner ⟨8441,by decide⟩) 133 (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8441_valid endpointValue8442_valid endpointPass8441_10
theorem atomReplay8441 : Numerics.SpanFeatureBounds (atomOwner ⟨8441,by decide⟩) (atomSpan ⟨8441,by decide⟩) (atomLeft ⟨8441,by decide⟩) (atomRight ⟨8441,by decide⟩) := by
  have hs : atomSpan ⟨8441,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8441,by decide⟩ = (⟨3789241057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8441,by decide⟩ = (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8441_0_0j0
  · exact n8441_0_0j1
  · exact n8441_0_0j2
  · exact n8441_0_0j3
  · exact n8441_0_0j4
  · exact n8441_0_0j5
  · exact n8441_0_0j6
  · exact n8441_0_0j7
  · exact n8441_0_0j8
  · exact n8441_0_0j9
  · exact n8441_0_0j10
private theorem n8442_0_0j0 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t0
private theorem n8442_0_0j1 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t1
private theorem n8442_0_0j2 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t2
private theorem n8442_0_0j3 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t3
private theorem n8442_0_0j5 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t5
private theorem n8442_0_0j6 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8442_0_0v (fun _ => activeSpan133) n8442_0_0t6
private theorem n8442_0_0j7 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t7
private theorem n8442_0_0j8 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t8
private theorem n8442_0_0j9 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8442_0_0v (by simp) n8442_0_0t9
private theorem n8442_0_0j4 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8442_valid endpointValue8443_valid endpointPass8442_4
private theorem n8442_0_0j10 : SpanFeatureComponent (atomOwner ⟨8442,by decide⟩) 133 (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) (⟨4283,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8442_valid endpointValue8443_valid endpointPass8442_10
theorem atomReplay8442 : Numerics.SpanFeatureBounds (atomOwner ⟨8442,by decide⟩) (atomSpan ⟨8442,by decide⟩) (atomLeft ⟨8442,by decide⟩) (atomRight ⟨8442,by decide⟩) := by
  have hs : atomSpan ⟨8442,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8442,by decide⟩ = (⟨30314261953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8442,by decide⟩ = (⟨4283,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8442_0_0j0
  · exact n8442_0_0j1
  · exact n8442_0_0j2
  · exact n8442_0_0j3
  · exact n8442_0_0j4
  · exact n8442_0_0j5
  · exact n8442_0_0j6
  · exact n8442_0_0j7
  · exact n8442_0_0j8
  · exact n8442_0_0j9
  · exact n8442_0_0j10
private theorem n8443_0_0j0 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t0
private theorem n8443_0_0j1 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t1
private theorem n8443_0_0j2 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t2
private theorem n8443_0_0j3 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t3
private theorem n8443_0_0j5 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t5
private theorem n8443_0_0j6 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8443_0_0v (fun _ => activeSpan133) n8443_0_0t6
private theorem n8443_0_0j7 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t7
private theorem n8443_0_0j8 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t8
private theorem n8443_0_0j9 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8443_0_0v (by simp) n8443_0_0t9
private theorem n8443_0_0j4 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8443_valid endpointValue8444_valid endpointPass8443_4
private theorem n8443_0_0j10 : SpanFeatureComponent (atomOwner ⟨8443,by decide⟩) 133 (⟨4283,6400,by decide,by decide⟩ : ℚ) (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8443_valid endpointValue8444_valid endpointPass8443_10
theorem atomReplay8443 : Numerics.SpanFeatureBounds (atomOwner ⟨8443,by decide⟩) (atomSpan ⟨8443,by decide⟩) (atomLeft ⟨8443,by decide⟩) (atomRight ⟨8443,by decide⟩) := by
  have hs : atomSpan ⟨8443,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8443,by decide⟩ = (⟨4283,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8443,by decide⟩ = (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8443_0_0j0
  · exact n8443_0_0j1
  · exact n8443_0_0j2
  · exact n8443_0_0j3
  · exact n8443_0_0j4
  · exact n8443_0_0j5
  · exact n8443_0_0j6
  · exact n8443_0_0j7
  · exact n8443_0_0j8
  · exact n8443_0_0j9
  · exact n8443_0_0j10
private theorem n8444_0_0j0 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t0
private theorem n8444_0_0j1 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t1
private theorem n8444_0_0j2 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t2
private theorem n8444_0_0j3 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t3
private theorem n8444_0_0j5 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t5
private theorem n8444_0_0j6 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8444_0_0v (fun _ => activeSpan133) n8444_0_0t6
private theorem n8444_0_0j7 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t7
private theorem n8444_0_0j8 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t8
private theorem n8444_0_0j9 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8444_0_0v (by simp) n8444_0_0t9
private theorem n8444_0_0j4 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8444_valid endpointValue8445_valid endpointPass8444_4
private theorem n8444_0_0j10 : SpanFeatureComponent (atomOwner ⟨8444,by decide⟩) 133 (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8444_valid endpointValue8445_valid endpointPass8444_10
theorem atomReplay8444 : Numerics.SpanFeatureBounds (atomOwner ⟨8444,by decide⟩) (atomSpan ⟨8444,by decide⟩) (atomLeft ⟨8444,by decide⟩) (atomRight ⟨8444,by decide⟩) := by
  have hs : atomSpan ⟨8444,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8444,by decide⟩ = (⟨30314925503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8444,by decide⟩ = (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8444_0_0j0
  · exact n8444_0_0j1
  · exact n8444_0_0j2
  · exact n8444_0_0j3
  · exact n8444_0_0j4
  · exact n8444_0_0j5
  · exact n8444_0_0j6
  · exact n8444_0_0j7
  · exact n8444_0_0j8
  · exact n8444_0_0j9
  · exact n8444_0_0j10
private theorem n8445_0_0j0 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t0
private theorem n8445_0_0j1 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t1
private theorem n8445_0_0j2 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t2
private theorem n8445_0_0j3 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t3
private theorem n8445_0_0j5 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t5
private theorem n8445_0_0j6 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8445_0_0v (fun _ => activeSpan133) n8445_0_0t6
private theorem n8445_0_0j7 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t7
private theorem n8445_0_0j8 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t8
private theorem n8445_0_0j9 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8445_0_0v (by simp) n8445_0_0t9
private theorem n8445_0_0j4 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8445_valid endpointValue8446_valid endpointPass8445_4
private theorem n8445_0_0j10 : SpanFeatureComponent (atomOwner ⟨8445,by decide⟩) 133 (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8445_valid endpointValue8446_valid endpointPass8445_10
theorem atomReplay8445 : Numerics.SpanFeatureBounds (atomOwner ⟨8445,by decide⟩) (atomSpan ⟨8445,by decide⟩) (atomLeft ⟨8445,by decide⟩) (atomRight ⟨8445,by decide⟩) := by
  have hs : atomSpan ⟨8445,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8445,by decide⟩ = (⟨3789406943,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8445,by decide⟩ = (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8445_0_0j0
  · exact n8445_0_0j1
  · exact n8445_0_0j2
  · exact n8445_0_0j3
  · exact n8445_0_0j4
  · exact n8445_0_0j5
  · exact n8445_0_0j6
  · exact n8445_0_0j7
  · exact n8445_0_0j8
  · exact n8445_0_0j9
  · exact n8445_0_0j10
private theorem n8446_0_0j0 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t0
private theorem n8446_0_0j1 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t1
private theorem n8446_0_0j2 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t2
private theorem n8446_0_0j3 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t3
private theorem n8446_0_0j5 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t5
private theorem n8446_0_0j6 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8446_0_0v (fun _ => activeSpan133) n8446_0_0t6
private theorem n8446_0_0j7 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t7
private theorem n8446_0_0j8 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t8
private theorem n8446_0_0j9 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8446_0_0v (by simp) n8446_0_0t9
private theorem n8446_0_0j4 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8446_valid endpointValue8447_valid endpointPass8446_4
private theorem n8446_0_0j10 : SpanFeatureComponent (atomOwner ⟨8446,by decide⟩) 133 (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) (⟨473686127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8446_valid endpointValue8447_valid endpointPass8446_10
theorem atomReplay8446 : Numerics.SpanFeatureBounds (atomOwner ⟨8446,by decide⟩) (atomSpan ⟨8446,by decide⟩) (atomLeft ⟨8446,by decide⟩) (atomRight ⟨8446,by decide⟩) := by
  have hs : atomSpan ⟨8446,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8446,by decide⟩ = (⟨1122799423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8446,by decide⟩ = (⟨473686127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8446_0_0j0
  · exact n8446_0_0j1
  · exact n8446_0_0j2
  · exact n8446_0_0j3
  · exact n8446_0_0j4
  · exact n8446_0_0j5
  · exact n8446_0_0j6
  · exact n8446_0_0j7
  · exact n8446_0_0j8
  · exact n8446_0_0j9
  · exact n8446_0_0j10
private theorem n8447_0_0j0 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t0
private theorem n8447_0_0j1 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t1
private theorem n8447_0_0j2 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t2
private theorem n8447_0_0j3 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t3
private theorem n8447_0_0j5 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t5
private theorem n8447_0_0j6 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8447_0_0v (fun _ => activeSpan133) n8447_0_0t6
private theorem n8447_0_0j7 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t7
private theorem n8447_0_0j8 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t8
private theorem n8447_0_0j9 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8447_0_0v (by simp) n8447_0_0t9
private theorem n8447_0_0j4 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8447_valid endpointValue8448_valid endpointPass8447_4
private theorem n8447_0_0j10 : SpanFeatureComponent (atomOwner ⟨8447,by decide⟩) 133 (⟨473686127,707788800,by decide,by decide⟩ : ℚ) (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8447_valid endpointValue8448_valid endpointPass8447_10
theorem atomReplay8447 : Numerics.SpanFeatureBounds (atomOwner ⟨8447,by decide⟩) (atomSpan ⟨8447,by decide⟩) (atomLeft ⟨8447,by decide⟩) (atomRight ⟨8447,by decide⟩) := by
  have hs : atomSpan ⟨8447,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8447,by decide⟩ = (⟨473686127,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8447,by decide⟩ = (⟨30316238659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8447_0_0j0
  · exact n8447_0_0j1
  · exact n8447_0_0j2
  · exact n8447_0_0j3
  · exact n8447_0_0j4
  · exact n8447_0_0j5
  · exact n8447_0_0j6
  · exact n8447_0_0j7
  · exact n8447_0_0j8
  · exact n8447_0_0j9
  · exact n8447_0_0j10

theorem replayPart263 : CoversIndices AtomReplayed 8416 8448 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8416 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8416
  · intro h
    exact atomReplay8417
  · intro h
    exact atomReplay8418
  · intro h
    exact atomReplay8419
  · intro h
    exact atomReplay8420
  · intro h
    exact atomReplay8421
  · intro h
    exact atomReplay8422
  · intro h
    exact atomReplay8423
  · intro h
    exact atomReplay8424
  · intro h
    exact atomReplay8425
  · intro h
    exact atomReplay8426
  · intro h
    exact atomReplay8427
  · intro h
    exact atomReplay8428
  · intro h
    exact atomReplay8429
  · intro h
    exact atomReplay8430
  · intro h
    exact atomReplay8431
  · intro h
    exact atomReplay8432
  · intro h
    exact atomReplay8433
  · intro h
    exact atomReplay8434
  · intro h
    exact atomReplay8435
  · intro h
    exact atomReplay8436
  · intro h
    exact atomReplay8437
  · intro h
    exact atomReplay8438
  · intro h
    exact atomReplay8439
  · intro h
    exact atomReplay8440
  · intro h
    exact atomReplay8441
  · intro h
    exact atomReplay8442
  · intro h
    exact atomReplay8443
  · intro h
    exact atomReplay8444
  · intro h
    exact atomReplay8445
  · intro h
    exact atomReplay8446
  · intro h
    exact atomReplay8447
end Frankl.CertificateFeature
