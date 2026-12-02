import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part030
import Frankl.CertificateFeatureReplay.Part028
import Frankl.CertificateActiveSets.Part019
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part010
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n960_0_0j0 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t0
private theorem n960_0_0j1 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t1
private theorem n960_0_0j2 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t2
private theorem n960_0_0j3 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t3
private theorem n960_0_0j5 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t5
private theorem n960_0_0j6 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n960_0_0v (fun _ => activeSpan79) n960_0_0t6
private theorem n960_0_0j7 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t7
private theorem n960_0_0j8 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t8
private theorem n960_0_0j9 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n960_0_0v (by simp) n960_0_0t9
private theorem n960_0_0j4 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue960_valid endpointValue961_valid endpointPass960_4
private theorem n960_0_0j10 : SpanFeatureComponent (atomOwner ⟨960,by decide⟩) 79 (⟨83823627,209715200,by decide,by decide⟩ : ℚ) (⟨884099,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue960_valid endpointValue961_valid endpointPass960_10
theorem atomReplay960 : Numerics.SpanFeatureBounds (atomOwner ⟨960,by decide⟩) (atomSpan ⟨960,by decide⟩) (atomLeft ⟨960,by decide⟩) (atomRight ⟨960,by decide⟩) := by
  have hs : atomSpan ⟨960,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨960,by decide⟩ = (⟨83823627,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨960,by decide⟩ = (⟨884099,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n960_0_0j0
  · exact n960_0_0j1
  · exact n960_0_0j2
  · exact n960_0_0j3
  · exact n960_0_0j4
  · exact n960_0_0j5
  · exact n960_0_0j6
  · exact n960_0_0j7
  · exact n960_0_0j8
  · exact n960_0_0j9
  · exact n960_0_0j10
private theorem n961_0_0j0 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t0
private theorem n961_0_0j1 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t1
private theorem n961_0_0j2 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t2
private theorem n961_0_0j3 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t3
private theorem n961_0_0j5 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t5
private theorem n961_0_0j6 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n961_0_0v (fun _ => activeSpan79) n961_0_0t6
private theorem n961_0_0j7 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t7
private theorem n961_0_0j8 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t8
private theorem n961_0_0j9 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n961_0_0v (by simp) n961_0_0t9
private theorem n961_0_0j4 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue961_valid endpointValue962_valid endpointPass961_4
private theorem n961_0_0j10 : SpanFeatureComponent (atomOwner ⟨961,by decide⟩) 79 (⟨884099,2211840,by decide,by decide⟩ : ℚ) (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue961_valid endpointValue962_valid endpointPass961_10
theorem atomReplay961 : Numerics.SpanFeatureBounds (atomOwner ⟨961,by decide⟩) (atomSpan ⟨961,by decide⟩) (atomLeft ⟨961,by decide⟩) (atomRight ⟨961,by decide⟩) := by
  have hs : atomSpan ⟨961,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨961,by decide⟩ = (⟨884099,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨961,by decide⟩ = (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n961_0_0j0
  · exact n961_0_0j1
  · exact n961_0_0j2
  · exact n961_0_0j3
  · exact n961_0_0j4
  · exact n961_0_0j5
  · exact n961_0_0j6
  · exact n961_0_0j7
  · exact n961_0_0j8
  · exact n961_0_0j9
  · exact n961_0_0j10
private theorem n962_0_0j0 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t0
private theorem n962_0_0j1 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t1
private theorem n962_0_0j2 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t2
private theorem n962_0_0j3 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t3
private theorem n962_0_0j5 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t5
private theorem n962_0_0j6 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n962_0_0v (fun _ => activeSpan79) n962_0_0t6
private theorem n962_0_0j7 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t7
private theorem n962_0_0j8 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t8
private theorem n962_0_0j9 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n962_0_0v (by simp) n962_0_0t9
private theorem n962_0_0j4 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue962_valid endpointValue963_valid endpointPass962_4
private theorem n962_0_0j10 : SpanFeatureComponent (atomOwner ⟨962,by decide⟩) 79 (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) (⟨10478713,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue962_valid endpointValue963_valid endpointPass962_10
theorem atomReplay962 : Numerics.SpanFeatureBounds (atomOwner ⟨962,by decide⟩) (atomSpan ⟨962,by decide⟩) (atomLeft ⟨962,by decide⟩) (atomRight ⟨962,by decide⟩) := by
  have hs : atomSpan ⟨962,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨962,by decide⟩ = (⟨452669627,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨962,by decide⟩ = (⟨10478713,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n962_0_0j0
  · exact n962_0_0j1
  · exact n962_0_0j2
  · exact n962_0_0j3
  · exact n962_0_0j4
  · exact n962_0_0j5
  · exact n962_0_0j6
  · exact n962_0_0j7
  · exact n962_0_0j8
  · exact n962_0_0j9
  · exact n962_0_0j10
private theorem n963_0_0j0 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t0
private theorem n963_0_0j1 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t1
private theorem n963_0_0j2 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t2
private theorem n963_0_0j3 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t3
private theorem n963_0_0j5 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t5
private theorem n963_0_0j6 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n963_0_0v (fun _ => activeSpan79) n963_0_0t6
private theorem n963_0_0j7 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t7
private theorem n963_0_0j8 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t8
private theorem n963_0_0j9 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n963_0_0v (by simp) n963_0_0t9
private theorem n963_0_0j4 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue963_valid endpointValue964_valid endpointPass963_4
private theorem n963_0_0j10 : SpanFeatureComponent (atomOwner ⟨963,by decide⟩) 79 (⟨10478713,26214400,by decide,by decide⟩ : ℚ) (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue963_valid endpointValue964_valid endpointPass963_10
theorem atomReplay963 : Numerics.SpanFeatureBounds (atomOwner ⟨963,by decide⟩) (atomSpan ⟨963,by decide⟩) (atomLeft ⟨963,by decide⟩) (atomRight ⟨963,by decide⟩) := by
  have hs : atomSpan ⟨963,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨963,by decide⟩ = (⟨10478713,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨963,by decide⟩ = (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n963_0_0j0
  · exact n963_0_0j1
  · exact n963_0_0j2
  · exact n963_0_0j3
  · exact n963_0_0j4
  · exact n963_0_0j5
  · exact n963_0_0j6
  · exact n963_0_0j7
  · exact n963_0_0j8
  · exact n963_0_0j9
  · exact n963_0_0j10
private theorem n964_0_0j0 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t0
private theorem n964_0_0j1 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t1
private theorem n964_0_0j2 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t2
private theorem n964_0_0j3 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t3
private theorem n964_0_0j5 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t5
private theorem n964_0_0j6 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n964_0_0v (fun _ => activeSpan79) n964_0_0t6
private theorem n964_0_0j7 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t7
private theorem n964_0_0j8 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t8
private theorem n964_0_0j9 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n964_0_0v (by simp) n964_0_0t9
private theorem n964_0_0j4 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue964_valid endpointValue965_valid endpointPass964_4
private theorem n964_0_0j10 : SpanFeatureComponent (atomOwner ⟨964,by decide⟩) 79 (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) (⟨35367301,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue964_valid endpointValue965_valid endpointPass964_10
theorem atomReplay964 : Numerics.SpanFeatureBounds (atomOwner ⟨964,by decide⟩) (atomSpan ⟨964,by decide⟩) (atomLeft ⟨964,by decide⟩) (atomRight ⟨964,by decide⟩) := by
  have hs : atomSpan ⟨964,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨964,by decide⟩ = (⟨2263455053,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨964,by decide⟩ = (⟨35367301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n964_0_0j0
  · exact n964_0_0j1
  · exact n964_0_0j2
  · exact n964_0_0j3
  · exact n964_0_0j4
  · exact n964_0_0j5
  · exact n964_0_0j6
  · exact n964_0_0j7
  · exact n964_0_0j8
  · exact n964_0_0j9
  · exact n964_0_0j10
private theorem n965_0_0j0 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t0
private theorem n965_0_0j1 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t1
private theorem n965_0_0j2 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t2
private theorem n965_0_0j3 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t3
private theorem n965_0_0j5 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t5
private theorem n965_0_0j6 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n965_0_0v (fun _ => activeSpan79) n965_0_0t6
private theorem n965_0_0j7 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t7
private theorem n965_0_0j8 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t8
private theorem n965_0_0j9 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n965_0_0v (by simp) n965_0_0t9
private theorem n965_0_0j4 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue965_valid endpointValue966_valid endpointPass965_4
private theorem n965_0_0j10 : SpanFeatureComponent (atomOwner ⟨965,by decide⟩) 79 (⟨35367301,88473600,by decide,by decide⟩ : ℚ) (⟨16767101,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue965_valid endpointValue966_valid endpointPass965_10
theorem atomReplay965 : Numerics.SpanFeatureBounds (atomOwner ⟨965,by decide⟩) (atomSpan ⟨965,by decide⟩) (atomLeft ⟨965,by decide⟩) (atomRight ⟨965,by decide⟩) := by
  have hs : atomSpan ⟨965,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨965,by decide⟩ = (⟨35367301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨965,by decide⟩ = (⟨16767101,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n965_0_0j0
  · exact n965_0_0j1
  · exact n965_0_0j2
  · exact n965_0_0j3
  · exact n965_0_0j4
  · exact n965_0_0j5
  · exact n965_0_0j6
  · exact n965_0_0j7
  · exact n965_0_0j8
  · exact n965_0_0j9
  · exact n965_0_0j10
private theorem n966_0_0j0 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t0
private theorem n966_0_0j1 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t1
private theorem n966_0_0j2 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t2
private theorem n966_0_0j3 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t3
private theorem n966_0_0j5 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t5
private theorem n966_0_0j6 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n966_0_0v (fun _ => activeSpan79) n966_0_0t6
private theorem n966_0_0j7 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t7
private theorem n966_0_0j8 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t8
private theorem n966_0_0j9 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n966_0_0v (by simp) n966_0_0t9
private theorem n966_0_0j4 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue966_valid endpointValue967_valid endpointPass966_4
private theorem n966_0_0j10 : SpanFeatureComponent (atomOwner ⟨966,by decide⟩) 79 (⟨16767101,41943040,by decide,by decide⟩ : ℚ) (⟨56590229,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue966_valid endpointValue967_valid endpointPass966_10
theorem atomReplay966 : Numerics.SpanFeatureBounds (atomOwner ⟨966,by decide⟩) (atomSpan ⟨966,by decide⟩) (atomLeft ⟨966,by decide⟩) (atomRight ⟨966,by decide⟩) := by
  have hs : atomSpan ⟨966,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨966,by decide⟩ = (⟨16767101,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨966,by decide⟩ = (⟨56590229,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n966_0_0j0
  · exact n966_0_0j1
  · exact n966_0_0j2
  · exact n966_0_0j3
  · exact n966_0_0j4
  · exact n966_0_0j5
  · exact n966_0_0j6
  · exact n966_0_0j7
  · exact n966_0_0j8
  · exact n966_0_0j9
  · exact n966_0_0j10
private theorem n967_0_0j0 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t0
private theorem n967_0_0j1 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t1
private theorem n967_0_0j2 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t2
private theorem n967_0_0j3 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t3
private theorem n967_0_0j5 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t5
private theorem n967_0_0j6 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n967_0_0v (fun _ => activeSpan79) n967_0_0t6
private theorem n967_0_0j7 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t7
private theorem n967_0_0j8 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t8
private theorem n967_0_0j9 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n967_0_0v (by simp) n967_0_0t9
private theorem n967_0_0j4 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue967_valid endpointValue968_valid endpointPass967_4
private theorem n967_0_0j10 : SpanFeatureComponent (atomOwner ⟨967,by decide⟩) 79 (⟨56590229,141557760,by decide,by decide⟩ : ℚ) (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue967_valid endpointValue968_valid endpointPass967_10
theorem atomReplay967 : Numerics.SpanFeatureBounds (atomOwner ⟨967,by decide⟩) (atomSpan ⟨967,by decide⟩) (atomLeft ⟨967,by decide⟩) (atomRight ⟨967,by decide⟩) := by
  have hs : atomSpan ⟨967,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨967,by decide⟩ = (⟨56590229,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨967,by decide⟩ = (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n967_0_0j0
  · exact n967_0_0j1
  · exact n967_0_0j2
  · exact n967_0_0j3
  · exact n967_0_0j4
  · exact n967_0_0j5
  · exact n967_0_0j6
  · exact n967_0_0j7
  · exact n967_0_0j8
  · exact n967_0_0j9
  · exact n967_0_0j10
private theorem n968_0_0j0 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t0
private theorem n968_0_0j1 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t1
private theorem n968_0_0j2 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t2
private theorem n968_0_0j3 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t3
private theorem n968_0_0j5 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t5
private theorem n968_0_0j6 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n968_0_0v (fun _ => activeSpan79) n968_0_0t6
private theorem n968_0_0j7 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t7
private theorem n968_0_0j8 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t8
private theorem n968_0_0j9 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n968_0_0v (by simp) n968_0_0t9
private theorem n968_0_0j4 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue968_valid endpointValue969_valid endpointPass968_4
private theorem n968_0_0j10 : SpanFeatureComponent (atomOwner ⟨968,by decide⟩) 79 (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) (⟨20469,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue968_valid endpointValue969_valid endpointPass968_10
theorem atomReplay968 : Numerics.SpanFeatureBounds (atomOwner ⟨968,by decide⟩) (atomSpan ⟨968,by decide⟩) (atomLeft ⟨968,by decide⟩) (atomRight ⟨968,by decide⟩) := by
  have hs : atomSpan ⟨968,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨968,by decide⟩ = (⟨2263658833,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨968,by decide⟩ = (⟨20469,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n968_0_0j0
  · exact n968_0_0j1
  · exact n968_0_0j2
  · exact n968_0_0j3
  · exact n968_0_0j4
  · exact n968_0_0j5
  · exact n968_0_0j6
  · exact n968_0_0j7
  · exact n968_0_0j8
  · exact n968_0_0j9
  · exact n968_0_0j10
private theorem n969_0_0j0 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t0
private theorem n969_0_0j1 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t1
private theorem n969_0_0j2 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t2
private theorem n969_0_0j3 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t3
private theorem n969_0_0j5 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t5
private theorem n969_0_0j6 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n969_0_0v (fun _ => activeSpan79) n969_0_0t6
private theorem n969_0_0j7 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t7
private theorem n969_0_0j8 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t8
private theorem n969_0_0j9 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n969_0_0v (by simp) n969_0_0t9
private theorem n969_0_0j4 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue969_valid endpointValue970_valid endpointPass969_4
private theorem n969_0_0j10 : SpanFeatureComponent (atomOwner ⟨969,by decide⟩) 79 (⟨20469,51200,by decide,by decide⟩ : ℚ) (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue969_valid endpointValue970_valid endpointPass969_10
theorem atomReplay969 : Numerics.SpanFeatureBounds (atomOwner ⟨969,by decide⟩) (atomSpan ⟨969,by decide⟩) (atomLeft ⟨969,by decide⟩) (atomRight ⟨969,by decide⟩) := by
  have hs : atomSpan ⟨969,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨969,by decide⟩ = (⟨20469,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨969,by decide⟩ = (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n969_0_0j0
  · exact n969_0_0j1
  · exact n969_0_0j2
  · exact n969_0_0j3
  · exact n969_0_0j4
  · exact n969_0_0j5
  · exact n969_0_0j6
  · exact n969_0_0j7
  · exact n969_0_0j8
  · exact n969_0_0j9
  · exact n969_0_0j10
private theorem n970_0_0j0 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t0
private theorem n970_0_0j1 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t1
private theorem n970_0_0j2 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t2
private theorem n970_0_0j3 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t3
private theorem n970_0_0j5 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t5
private theorem n970_0_0j6 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n970_0_0v (fun _ => activeSpan79) n970_0_0t6
private theorem n970_0_0j7 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t7
private theorem n970_0_0j8 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t8
private theorem n970_0_0j9 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n970_0_0v (by simp) n970_0_0t9
private theorem n970_0_0j4 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue970_valid endpointValue971_valid endpointPass970_4
private theorem n970_0_0j10 : SpanFeatureComponent (atomOwner ⟨970,by decide⟩) 79 (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) (⟨56595067,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue970_valid endpointValue971_valid endpointPass970_10
theorem atomReplay970 : Numerics.SpanFeatureBounds (atomOwner ⟨970,by decide⟩) (atomSpan ⟨970,by decide⟩) (atomLeft ⟨970,by decide⟩) (atomRight ⟨970,by decide⟩) := by
  have hs : atomSpan ⟨970,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨970,by decide⟩ = (⟨2263755599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨970,by decide⟩ = (⟨56595067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n970_0_0j0
  · exact n970_0_0j1
  · exact n970_0_0j2
  · exact n970_0_0j3
  · exact n970_0_0j4
  · exact n970_0_0j5
  · exact n970_0_0j6
  · exact n970_0_0j7
  · exact n970_0_0j8
  · exact n970_0_0j9
  · exact n970_0_0j10
private theorem n971_0_0j0 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t0
private theorem n971_0_0j1 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t1
private theorem n971_0_0j2 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t2
private theorem n971_0_0j3 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t3
private theorem n971_0_0j5 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t5
private theorem n971_0_0j6 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n971_0_0v (fun _ => activeSpan79) n971_0_0t6
private theorem n971_0_0j7 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t7
private theorem n971_0_0j8 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t8
private theorem n971_0_0j9 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n971_0_0v (by simp) n971_0_0t9
private theorem n971_0_0j4 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue971_valid endpointValue972_valid endpointPass971_4
private theorem n971_0_0j10 : SpanFeatureComponent (atomOwner ⟨971,by decide⟩) 79 (⟨56595067,141557760,by decide,by decide⟩ : ℚ) (⟨16769251,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue971_valid endpointValue972_valid endpointPass971_10
theorem atomReplay971 : Numerics.SpanFeatureBounds (atomOwner ⟨971,by decide⟩) (atomSpan ⟨971,by decide⟩) (atomLeft ⟨971,by decide⟩) (atomRight ⟨971,by decide⟩) := by
  have hs : atomSpan ⟨971,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨971,by decide⟩ = (⟨56595067,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨971,by decide⟩ = (⟨16769251,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n971_0_0j0
  · exact n971_0_0j1
  · exact n971_0_0j2
  · exact n971_0_0j3
  · exact n971_0_0j4
  · exact n971_0_0j5
  · exact n971_0_0j6
  · exact n971_0_0j7
  · exact n971_0_0j8
  · exact n971_0_0j9
  · exact n971_0_0j10
private theorem n972_0_0j0 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t0
private theorem n972_0_0j1 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t1
private theorem n972_0_0j2 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t2
private theorem n972_0_0j3 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t3
private theorem n972_0_0j5 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t5
private theorem n972_0_0j6 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n972_0_0v (fun _ => activeSpan79) n972_0_0t6
private theorem n972_0_0j7 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t7
private theorem n972_0_0j8 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t8
private theorem n972_0_0j9 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n972_0_0v (by simp) n972_0_0t9
private theorem n972_0_0j4 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue972_valid endpointValue973_valid endpointPass972_4
private theorem n972_0_0j10 : SpanFeatureComponent (atomOwner ⟨972,by decide⟩) 79 (⟨16769251,41943040,by decide,by decide⟩ : ℚ) (⟨35373347,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue972_valid endpointValue973_valid endpointPass972_10
theorem atomReplay972 : Numerics.SpanFeatureBounds (atomOwner ⟨972,by decide⟩) (atomSpan ⟨972,by decide⟩) (atomLeft ⟨972,by decide⟩) (atomRight ⟨972,by decide⟩) := by
  have hs : atomSpan ⟨972,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨972,by decide⟩ = (⟨16769251,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨972,by decide⟩ = (⟨35373347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n972_0_0j0
  · exact n972_0_0j1
  · exact n972_0_0j2
  · exact n972_0_0j3
  · exact n972_0_0j4
  · exact n972_0_0j5
  · exact n972_0_0j6
  · exact n972_0_0j7
  · exact n972_0_0j8
  · exact n972_0_0j9
  · exact n972_0_0j10
private theorem n973_0_0j0 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t0
private theorem n973_0_0j1 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t1
private theorem n973_0_0j2 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t2
private theorem n973_0_0j3 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t3
private theorem n973_0_0j5 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t5
private theorem n973_0_0j6 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n973_0_0v (fun _ => activeSpan79) n973_0_0t6
private theorem n973_0_0j7 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t7
private theorem n973_0_0j8 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t8
private theorem n973_0_0j9 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n973_0_0v (by simp) n973_0_0t9
private theorem n973_0_0j4 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue973_valid endpointValue974_valid endpointPass973_4
private theorem n973_0_0j10 : SpanFeatureComponent (atomOwner ⟨973,by decide⟩) 79 (⟨35373347,88473600,by decide,by decide⟩ : ℚ) (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue973_valid endpointValue974_valid endpointPass973_10
theorem atomReplay973 : Numerics.SpanFeatureBounds (atomOwner ⟨973,by decide⟩) (atomSpan ⟨973,by decide⟩) (atomLeft ⟨973,by decide⟩) (atomRight ⟨973,by decide⟩) := by
  have hs : atomSpan ⟨973,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨973,by decide⟩ = (⟨35373347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨973,by decide⟩ = (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n973_0_0j0
  · exact n973_0_0j1
  · exact n973_0_0j2
  · exact n973_0_0j3
  · exact n973_0_0j4
  · exact n973_0_0j5
  · exact n973_0_0j6
  · exact n973_0_0j7
  · exact n973_0_0j8
  · exact n973_0_0j9
  · exact n973_0_0j10
private theorem n974_0_0j0 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t0
private theorem n974_0_0j1 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t1
private theorem n974_0_0j2 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t2
private theorem n974_0_0j3 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t3
private theorem n974_0_0j5 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t5
private theorem n974_0_0j6 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n974_0_0v (fun _ => activeSpan79) n974_0_0t6
private theorem n974_0_0j7 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t7
private theorem n974_0_0j8 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t8
private theorem n974_0_0j9 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n974_0_0v (by simp) n974_0_0t9
private theorem n974_0_0j4 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue974_valid endpointValue975_valid endpointPass974_4
private theorem n974_0_0j10 : SpanFeatureComponent (atomOwner ⟨974,by decide⟩) 79 (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) (⟨10481399,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue974_valid endpointValue975_valid endpointPass974_10
theorem atomReplay974 : Numerics.SpanFeatureBounds (atomOwner ⟨974,by decide⟩) (atomSpan ⟨974,by decide⟩) (atomLeft ⟨974,by decide⟩) (atomRight ⟨974,by decide⟩) := by
  have hs : atomSpan ⟨974,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨974,by decide⟩ = (⟨2263938643,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨974,by decide⟩ = (⟨10481399,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n974_0_0j0
  · exact n974_0_0j1
  · exact n974_0_0j2
  · exact n974_0_0j3
  · exact n974_0_0j4
  · exact n974_0_0j5
  · exact n974_0_0j6
  · exact n974_0_0j7
  · exact n974_0_0j8
  · exact n974_0_0j9
  · exact n974_0_0j10
private theorem n975_0_0j0 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t0
private theorem n975_0_0j1 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t1
private theorem n975_0_0j2 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t2
private theorem n975_0_0j3 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t3
private theorem n975_0_0j5 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t5
private theorem n975_0_0j6 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n975_0_0v (fun _ => activeSpan79) n975_0_0t6
private theorem n975_0_0j7 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t7
private theorem n975_0_0j8 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t8
private theorem n975_0_0j9 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n975_0_0v (by simp) n975_0_0t9
private theorem n975_0_0j4 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue975_valid endpointValue976_valid endpointPass975_4
private theorem n975_0_0j10 : SpanFeatureComponent (atomOwner ⟨975,by decide⟩) 79 (⟨10481399,26214400,by decide,by decide⟩ : ℚ) (⟨90560993,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue975_valid endpointValue976_valid endpointPass975_10
theorem atomReplay975 : Numerics.SpanFeatureBounds (atomOwner ⟨975,by decide⟩) (atomSpan ⟨975,by decide⟩) (atomLeft ⟨975,by decide⟩) (atomRight ⟨975,by decide⟩) := by
  have hs : atomSpan ⟨975,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨975,by decide⟩ = (⟨10481399,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨975,by decide⟩ = (⟨90560993,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n975_0_0j0
  · exact n975_0_0j1
  · exact n975_0_0j2
  · exact n975_0_0j3
  · exact n975_0_0j4
  · exact n975_0_0j5
  · exact n975_0_0j6
  · exact n975_0_0j7
  · exact n975_0_0j8
  · exact n975_0_0j9
  · exact n975_0_0j10
private theorem n976_0_0j0 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t0
private theorem n976_0_0j1 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t1
private theorem n976_0_0j2 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t2
private theorem n976_0_0j3 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t3
private theorem n976_0_0j5 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t5
private theorem n976_0_0j6 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n976_0_0v (fun _ => activeSpan79) n976_0_0t6
private theorem n976_0_0j7 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t7
private theorem n976_0_0j8 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t8
private theorem n976_0_0j9 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n976_0_0v (by simp) n976_0_0t9
private theorem n976_0_0j4 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue976_valid endpointValue977_valid endpointPass976_4
private theorem n976_0_0j10 : SpanFeatureComponent (atomOwner ⟨976,by decide⟩) 79 (⟨90560993,226492416,by decide,by decide⟩ : ℚ) (⟨884401,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue976_valid endpointValue977_valid endpointPass976_10
theorem atomReplay976 : Numerics.SpanFeatureBounds (atomOwner ⟨976,by decide⟩) (atomSpan ⟨976,by decide⟩) (atomLeft ⟨976,by decide⟩) (atomRight ⟨976,by decide⟩) := by
  have hs : atomSpan ⟨976,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨976,by decide⟩ = (⟨90560993,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨976,by decide⟩ = (⟨884401,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n976_0_0j0
  · exact n976_0_0j1
  · exact n976_0_0j2
  · exact n976_0_0j3
  · exact n976_0_0j4
  · exact n976_0_0j5
  · exact n976_0_0j6
  · exact n976_0_0j7
  · exact n976_0_0j8
  · exact n976_0_0j9
  · exact n976_0_0j10
private theorem n977_0_0j0 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t0
private theorem n977_0_0j1 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t1
private theorem n977_0_0j2 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t2
private theorem n977_0_0j3 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t3
private theorem n977_0_0j5 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t5
private theorem n977_0_0j6 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n977_0_0v (fun _ => activeSpan79) n977_0_0t6
private theorem n977_0_0j7 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t7
private theorem n977_0_0j8 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t8
private theorem n977_0_0j9 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n977_0_0v (by simp) n977_0_0t9
private theorem n977_0_0j4 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue977_valid endpointValue978_valid endpointPass977_4
private theorem n977_0_0j10 : SpanFeatureComponent (atomOwner ⟨977,by decide⟩) 79 (⟨884401,2211840,by decide,by decide⟩ : ℚ) (⟨83855829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue977_valid endpointValue978_valid endpointPass977_10
theorem atomReplay977 : Numerics.SpanFeatureBounds (atomOwner ⟨977,by decide⟩) (atomSpan ⟨977,by decide⟩) (atomLeft ⟨977,by decide⟩) (atomRight ⟨977,by decide⟩) := by
  have hs : atomSpan ⟨977,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨977,by decide⟩ = (⟨884401,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨977,by decide⟩ = (⟨83855829,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n977_0_0j0
  · exact n977_0_0j1
  · exact n977_0_0j2
  · exact n977_0_0j3
  · exact n977_0_0j4
  · exact n977_0_0j5
  · exact n977_0_0j6
  · exact n977_0_0j7
  · exact n977_0_0j8
  · exact n977_0_0j9
  · exact n977_0_0j10
private theorem n978_0_0j0 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t0
private theorem n978_0_0j1 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t1
private theorem n978_0_0j2 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t2
private theorem n978_0_0j3 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t3
private theorem n978_0_0j5 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t5
private theorem n978_0_0j6 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n978_0_0v (fun _ => activeSpan79) n978_0_0t6
private theorem n978_0_0j7 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t7
private theorem n978_0_0j8 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t8
private theorem n978_0_0j9 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n978_0_0v (by simp) n978_0_0t9
private theorem n978_0_0j4 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue978_valid endpointValue979_valid endpointPass978_4
private theorem n978_0_0j10 : SpanFeatureComponent (atomOwner ⟨978,by decide⟩) 79 (⟨83855829,209715200,by decide,by decide⟩ : ℚ) (⟨283018411,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue978_valid endpointValue979_valid endpointPass978_10
theorem atomReplay978 : Numerics.SpanFeatureBounds (atomOwner ⟨978,by decide⟩) (atomSpan ⟨978,by decide⟩) (atomLeft ⟨978,by decide⟩) (atomRight ⟨978,by decide⟩) := by
  have hs : atomSpan ⟨978,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨978,by decide⟩ = (⟨83855829,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨978,by decide⟩ = (⟨283018411,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n978_0_0j0
  · exact n978_0_0j1
  · exact n978_0_0j2
  · exact n978_0_0j3
  · exact n978_0_0j4
  · exact n978_0_0j5
  · exact n978_0_0j6
  · exact n978_0_0j7
  · exact n978_0_0j8
  · exact n978_0_0j9
  · exact n978_0_0j10
private theorem n979_0_0j0 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t0
private theorem n979_0_0j1 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t1
private theorem n979_0_0j2 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t2
private theorem n979_0_0j3 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t3
private theorem n979_0_0j5 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t5
private theorem n979_0_0j6 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n979_0_0v (fun _ => activeSpan79) n979_0_0t6
private theorem n979_0_0j7 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t7
private theorem n979_0_0j8 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t8
private theorem n979_0_0j9 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n979_0_0v (by simp) n979_0_0t9
private theorem n979_0_0j4 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue979_valid endpointValue980_valid endpointPass979_4
private theorem n979_0_0j10 : SpanFeatureComponent (atomOwner ⟨979,by decide⟩) 79 (⟨283018411,707788800,by decide,by decide⟩ : ℚ) (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue979_valid endpointValue980_valid endpointPass979_10
theorem atomReplay979 : Numerics.SpanFeatureBounds (atomOwner ⟨979,by decide⟩) (atomSpan ⟨979,by decide⟩) (atomLeft ⟨979,by decide⟩) (atomRight ⟨979,by decide⟩) := by
  have hs : atomSpan ⟨979,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨979,by decide⟩ = (⟨283018411,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨979,by decide⟩ = (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n979_0_0j0
  · exact n979_0_0j1
  · exact n979_0_0j2
  · exact n979_0_0j3
  · exact n979_0_0j4
  · exact n979_0_0j5
  · exact n979_0_0j6
  · exact n979_0_0j7
  · exact n979_0_0j8
  · exact n979_0_0j9
  · exact n979_0_0j10
private theorem n980_0_0j0 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t0
private theorem n980_0_0j1 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t1
private theorem n980_0_0j2 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t2
private theorem n980_0_0j3 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t3
private theorem n980_0_0j5 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t5
private theorem n980_0_0j6 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n980_0_0v (fun _ => activeSpan79) n980_0_0t6
private theorem n980_0_0j7 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t7
private theorem n980_0_0j8 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t8
private theorem n980_0_0j9 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n980_0_0v (by simp) n980_0_0t9
private theorem n980_0_0j4 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue980_valid endpointValue981_valid endpointPass980_4
private theorem n980_0_0j10 : SpanFeatureComponent (atomOwner ⟨980,by decide⟩) 79 (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) (⟨262063,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue980_valid endpointValue981_valid endpointPass980_10
theorem atomReplay980 : Numerics.SpanFeatureBounds (atomOwner ⟨980,by decide⟩) (atomSpan ⟨980,by decide⟩) (atomLeft ⟨980,by decide⟩) (atomRight ⟨980,by decide⟩) := by
  have hs : atomSpan ⟨980,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨980,by decide⟩ = (⟨2264186269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨980,by decide⟩ = (⟨262063,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n980_0_0j0
  · exact n980_0_0j1
  · exact n980_0_0j2
  · exact n980_0_0j3
  · exact n980_0_0j4
  · exact n980_0_0j5
  · exact n980_0_0j6
  · exact n980_0_0j7
  · exact n980_0_0j8
  · exact n980_0_0j9
  · exact n980_0_0j10
private theorem n981_0_0j0 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t0
private theorem n981_0_0j1 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t1
private theorem n981_0_0j2 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t2
private theorem n981_0_0j3 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t3
private theorem n981_0_0j5 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t5
private theorem n981_0_0j6 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n981_0_0v (fun _ => activeSpan79) n981_0_0t6
private theorem n981_0_0j7 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t7
private theorem n981_0_0j8 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t8
private theorem n981_0_0j9 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n981_0_0v (by simp) n981_0_0t9
private theorem n981_0_0j4 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue981_valid endpointValue982_valid endpointPass981_4
private theorem n981_0_0j10 : SpanFeatureComponent (atomOwner ⟨981,by decide⟩) 79 (⟨262063,655360,by decide,by decide⟩ : ℚ) (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue981_valid endpointValue982_valid endpointPass981_10
theorem atomReplay981 : Numerics.SpanFeatureBounds (atomOwner ⟨981,by decide⟩) (atomSpan ⟨981,by decide⟩) (atomLeft ⟨981,by decide⟩) (atomRight ⟨981,by decide⟩) := by
  have hs : atomSpan ⟨981,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨981,by decide⟩ = (⟨262063,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨981,by decide⟩ = (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n981_0_0j0
  · exact n981_0_0j1
  · exact n981_0_0j2
  · exact n981_0_0j3
  · exact n981_0_0j4
  · exact n981_0_0j5
  · exact n981_0_0j6
  · exact n981_0_0j7
  · exact n981_0_0j8
  · exact n981_0_0j9
  · exact n981_0_0j10
private theorem n982_0_0j0 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t0
private theorem n982_0_0j1 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t1
private theorem n982_0_0j2 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t2
private theorem n982_0_0j3 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t3
private theorem n982_0_0j5 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t5
private theorem n982_0_0j6 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n982_0_0v (fun _ => activeSpan79) n982_0_0t6
private theorem n982_0_0j7 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t7
private theorem n982_0_0j8 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t8
private theorem n982_0_0j9 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n982_0_0v (by simp) n982_0_0t9
private theorem n982_0_0j4 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue982_valid endpointValue983_valid endpointPass982_4
private theorem n982_0_0j10 : SpanFeatureComponent (atomOwner ⟨982,by decide⟩) 79 (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) (⟨283037201,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue982_valid endpointValue983_valid endpointPass982_10
theorem atomReplay982 : Numerics.SpanFeatureBounds (atomOwner ⟨982,by decide⟩) (atomSpan ⟨982,by decide⟩) (atomLeft ⟨982,by decide⟩) (atomRight ⟨982,by decide⟩) := by
  have hs : atomSpan ⟨982,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨982,by decide⟩ = (⟨452852287,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨982,by decide⟩ = (⟨283037201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n982_0_0j0
  · exact n982_0_0j1
  · exact n982_0_0j2
  · exact n982_0_0j3
  · exact n982_0_0j4
  · exact n982_0_0j5
  · exact n982_0_0j6
  · exact n982_0_0j7
  · exact n982_0_0j8
  · exact n982_0_0j9
  · exact n982_0_0j10
private theorem n983_0_0j0 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t0
private theorem n983_0_0j1 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t1
private theorem n983_0_0j2 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t2
private theorem n983_0_0j3 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t3
private theorem n983_0_0j5 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t5
private theorem n983_0_0j6 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n983_0_0v (fun _ => activeSpan79) n983_0_0t6
private theorem n983_0_0j7 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t7
private theorem n983_0_0j8 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t8
private theorem n983_0_0j9 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n983_0_0v (by simp) n983_0_0t9
private theorem n983_0_0j4 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue983_valid endpointValue984_valid endpointPass983_4
private theorem n983_0_0j10 : SpanFeatureComponent (atomOwner ⟨983,by decide⟩) 79 (⟨283037201,707788800,by decide,by decide⟩ : ℚ) (⟨83864179,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue983_valid endpointValue984_valid endpointPass983_10
theorem atomReplay983 : Numerics.SpanFeatureBounds (atomOwner ⟨983,by decide⟩) (atomSpan ⟨983,by decide⟩) (atomLeft ⟨983,by decide⟩) (atomRight ⟨983,by decide⟩) := by
  have hs : atomSpan ⟨983,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨983,by decide⟩ = (⟨283037201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨983,by decide⟩ = (⟨83864179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n983_0_0j0
  · exact n983_0_0j1
  · exact n983_0_0j2
  · exact n983_0_0j3
  · exact n983_0_0j4
  · exact n983_0_0j5
  · exact n983_0_0j6
  · exact n983_0_0j7
  · exact n983_0_0j8
  · exact n983_0_0j9
  · exact n983_0_0j10
private theorem n984_0_0j0 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t0
private theorem n984_0_0j1 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t1
private theorem n984_0_0j2 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t2
private theorem n984_0_0j3 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t3
private theorem n984_0_0j5 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t5
private theorem n984_0_0j6 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n984_0_0v (fun _ => activeSpan79) n984_0_0t6
private theorem n984_0_0j7 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t7
private theorem n984_0_0j8 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t8
private theorem n984_0_0j9 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n984_0_0v (by simp) n984_0_0t9
private theorem n984_0_0j4 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue984_valid endpointValue985_valid endpointPass984_4
private theorem n984_0_0j10 : SpanFeatureComponent (atomOwner ⟨984,by decide⟩) 79 (⟨83864179,209715200,by decide,by decide⟩ : ℚ) (⟨69103,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue984_valid endpointValue985_valid endpointPass984_10
theorem atomReplay984 : Numerics.SpanFeatureBounds (atomOwner ⟨984,by decide⟩) (atomSpan ⟨984,by decide⟩) (atomLeft ⟨984,by decide⟩) (atomRight ⟨984,by decide⟩) := by
  have hs : atomSpan ⟨984,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨984,by decide⟩ = (⟨83864179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨984,by decide⟩ = (⟨69103,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n984_0_0j0
  · exact n984_0_0j1
  · exact n984_0_0j2
  · exact n984_0_0j3
  · exact n984_0_0j4
  · exact n984_0_0j5
  · exact n984_0_0j6
  · exact n984_0_0j7
  · exact n984_0_0j8
  · exact n984_0_0j9
  · exact n984_0_0j10
private theorem n985_0_0j0 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t0
private theorem n985_0_0j1 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t1
private theorem n985_0_0j2 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t2
private theorem n985_0_0j3 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t3
private theorem n985_0_0j5 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t5
private theorem n985_0_0j6 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n985_0_0v (fun _ => activeSpan79) n985_0_0t6
private theorem n985_0_0j7 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t7
private theorem n985_0_0j8 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t8
private theorem n985_0_0j9 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n985_0_0v (by simp) n985_0_0t9
private theorem n985_0_0j4 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue985_valid endpointValue986_valid endpointPass985_4
private theorem n985_0_0j10 : SpanFeatureComponent (atomOwner ⟨985,by decide⟩) 79 (⟨69103,172800,by decide,by decide⟩ : ℚ) (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue985_valid endpointValue986_valid endpointPass985_10
theorem atomReplay985 : Numerics.SpanFeatureBounds (atomOwner ⟨985,by decide⟩) (atomSpan ⟨985,by decide⟩) (atomLeft ⟨985,by decide⟩) (atomRight ⟨985,by decide⟩) := by
  have hs : atomSpan ⟨985,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨985,by decide⟩ = (⟨69103,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨985,by decide⟩ = (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n985_0_0j0
  · exact n985_0_0j1
  · exact n985_0_0j2
  · exact n985_0_0j3
  · exact n985_0_0j4
  · exact n985_0_0j5
  · exact n985_0_0j6
  · exact n985_0_0j7
  · exact n985_0_0j8
  · exact n985_0_0j9
  · exact n985_0_0j10
private theorem n986_0_0j0 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t0
private theorem n986_0_0j1 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t1
private theorem n986_0_0j2 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t2
private theorem n986_0_0j3 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t3
private theorem n986_0_0j5 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t5
private theorem n986_0_0j6 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n986_0_0v (fun _ => activeSpan79) n986_0_0t6
private theorem n986_0_0j7 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t7
private theorem n986_0_0j8 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t8
private theorem n986_0_0j9 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n986_0_0v (by simp) n986_0_0t9
private theorem n986_0_0j4 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue986_valid endpointValue987_valid endpointPass986_4
private theorem n986_0_0j10 : SpanFeatureComponent (atomOwner ⟨986,by decide⟩) 79 (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue986_valid endpointValue987_valid endpointPass986_10
theorem atomReplay986 : Numerics.SpanFeatureBounds (atomOwner ⟨986,by decide⟩) (atomSpan ⟨986,by decide⟩) (atomLeft ⟨986,by decide⟩) (atomRight ⟨986,by decide⟩) := by
  have hs : atomSpan ⟨986,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨986,by decide⟩ = (⟨452880083,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨986,by decide⟩ = (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n986_0_0j0
  · exact n986_0_0j1
  · exact n986_0_0j2
  · exact n986_0_0j3
  · exact n986_0_0j4
  · exact n986_0_0j5
  · exact n986_0_0j6
  · exact n986_0_0j7
  · exact n986_0_0j8
  · exact n986_0_0j9
  · exact n986_0_0j10
private theorem n987_0_0j0 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t0
private theorem n987_0_0j1 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t1
private theorem n987_0_0j2 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t2
private theorem n987_0_0j3 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t3
private theorem n987_0_0j5 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t5
private theorem n987_0_0j6 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n987_0_0v (fun _ => activeSpan79) n987_0_0t6
private theorem n987_0_0j7 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t7
private theorem n987_0_0j8 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t8
private theorem n987_0_0j9 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n987_0_0v (by simp) n987_0_0t9
private theorem n987_0_0j4 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue987_valid endpointValue988_valid endpointPass987_4
private theorem n987_0_0j10 : SpanFeatureComponent (atomOwner ⟨987,by decide⟩) 79 (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) (⟨2096697,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue987_valid endpointValue988_valid endpointPass987_10
theorem atomReplay987 : Numerics.SpanFeatureBounds (atomOwner ⟨987,by decide⟩) (atomSpan ⟨987,by decide⟩) (atomLeft ⟨987,by decide⟩) (atomRight ⟨987,by decide⟩) := by
  have hs : atomSpan ⟨987,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨987,by decide⟩ = (⟨18115333669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨987,by decide⟩ = (⟨2096697,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n987_0_0j0
  · exact n987_0_0j1
  · exact n987_0_0j2
  · exact n987_0_0j3
  · exact n987_0_0j4
  · exact n987_0_0j5
  · exact n987_0_0j6
  · exact n987_0_0j7
  · exact n987_0_0j8
  · exact n987_0_0j9
  · exact n987_0_0j10
private theorem n988_0_0j0 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t0
private theorem n988_0_0j1 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t1
private theorem n988_0_0j2 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t2
private theorem n988_0_0j3 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t3
private theorem n988_0_0j5 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t5
private theorem n988_0_0j6 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n988_0_0v (fun _ => activeSpan79) n988_0_0t6
private theorem n988_0_0j7 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t7
private theorem n988_0_0j8 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t8
private theorem n988_0_0j9 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n988_0_0v (by simp) n988_0_0t9
private theorem n988_0_0j4 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue988_valid endpointValue989_valid endpointPass988_4
private theorem n988_0_0j10 : SpanFeatureComponent (atomOwner ⟨988,by decide⟩) 79 (⟨2096697,5242880,by decide,by decide⟩ : ℚ) (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue988_valid endpointValue989_valid endpointPass988_10
theorem atomReplay988 : Numerics.SpanFeatureBounds (atomOwner ⟨988,by decide⟩) (atomSpan ⟨988,by decide⟩) (atomLeft ⟨988,by decide⟩) (atomRight ⟨988,by decide⟩) := by
  have hs : atomSpan ⟨988,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨988,by decide⟩ = (⟨2096697,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨988,by decide⟩ = (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n988_0_0j0
  · exact n988_0_0j1
  · exact n988_0_0j2
  · exact n988_0_0j3
  · exact n988_0_0j4
  · exact n988_0_0j5
  · exact n988_0_0j6
  · exact n988_0_0j7
  · exact n988_0_0j8
  · exact n988_0_0j9
  · exact n988_0_0j10
private theorem n989_0_0j0 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t0
private theorem n989_0_0j1 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t1
private theorem n989_0_0j2 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t2
private theorem n989_0_0j3 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t3
private theorem n989_0_0j5 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t5
private theorem n989_0_0j6 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n989_0_0v (fun _ => activeSpan79) n989_0_0t6
private theorem n989_0_0j7 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t7
private theorem n989_0_0j8 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t8
private theorem n989_0_0j9 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n989_0_0v (by simp) n989_0_0t9
private theorem n989_0_0j4 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue989_valid endpointValue990_valid endpointPass989_4
private theorem n989_0_0j10 : SpanFeatureComponent (atomOwner ⟨989,by decide⟩) 79 (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue989_valid endpointValue990_valid endpointPass989_10
theorem atomReplay989 : Numerics.SpanFeatureBounds (atomOwner ⟨989,by decide⟩) (atomSpan ⟨989,by decide⟩) (atomLeft ⟨989,by decide⟩) (atomRight ⟨989,by decide⟩) := by
  have hs : atomSpan ⟨989,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨989,by decide⟩ = (⟨18115588547,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨989,by decide⟩ = (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n989_0_0j0
  · exact n989_0_0j1
  · exact n989_0_0j2
  · exact n989_0_0j3
  · exact n989_0_0j4
  · exact n989_0_0j5
  · exact n989_0_0j6
  · exact n989_0_0j7
  · exact n989_0_0j8
  · exact n989_0_0j9
  · exact n989_0_0j10
private theorem n990_0_0j0 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t0
private theorem n990_0_0j1 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t1
private theorem n990_0_0j2 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t2
private theorem n990_0_0j3 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t3
private theorem n990_0_0j5 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t5
private theorem n990_0_0j6 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n990_0_0v (fun _ => activeSpan79) n990_0_0t6
private theorem n990_0_0j7 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t7
private theorem n990_0_0j8 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t8
private theorem n990_0_0j9 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n990_0_0v (by simp) n990_0_0t9
private theorem n990_0_0j4 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue990_valid endpointValue991_valid endpointPass990_4
private theorem n990_0_0j10 : SpanFeatureComponent (atomOwner ⟨990,by decide⟩) 79 (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) (⟨26838275,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue990_valid endpointValue991_valid endpointPass990_10
theorem atomReplay990 : Numerics.SpanFeatureBounds (atomOwner ⟨990,by decide⟩) (atomSpan ⟨990,by decide⟩) (atomLeft ⟨990,by decide⟩) (atomRight ⟨990,by decide⟩) := by
  have hs : atomSpan ⟨990,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨990,by decide⟩ = (⟨2264464133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨990,by decide⟩ = (⟨26838275,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n990_0_0j0
  · exact n990_0_0j1
  · exact n990_0_0j2
  · exact n990_0_0j3
  · exact n990_0_0j4
  · exact n990_0_0j5
  · exact n990_0_0j6
  · exact n990_0_0j7
  · exact n990_0_0j8
  · exact n990_0_0j9
  · exact n990_0_0j10
private theorem n991_0_0j0 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t0
private theorem n991_0_0j1 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t1
private theorem n991_0_0j2 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t2
private theorem n991_0_0j3 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t3
private theorem n991_0_0j5 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t5
private theorem n991_0_0j6 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes79) n991_0_0v (fun _ => activeSpan79) n991_0_0t6
private theorem n991_0_0j7 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t7
private theorem n991_0_0j8 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t8
private theorem n991_0_0j9 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n991_0_0v (by simp) n991_0_0t9
private theorem n991_0_0j4 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion86.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue991_valid endpointValue992_valid endpointPass991_4
private theorem n991_0_0j10 : SpanFeatureComponent (atomOwner ⟨991,by decide⟩) 79 (⟨26838275,67108864,by decide,by decide⟩ : ℚ) (⟨35382727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion306.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue991_valid endpointValue992_valid endpointPass991_10
theorem atomReplay991 : Numerics.SpanFeatureBounds (atomOwner ⟨991,by decide⟩) (atomSpan ⟨991,by decide⟩) (atomLeft ⟨991,by decide⟩) (atomRight ⟨991,by decide⟩) := by
  have hs : atomSpan ⟨991,by decide⟩ = 79 := by decide +kernel
  have hl : atomLeft ⟨991,by decide⟩ = (⟨26838275,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨991,by decide⟩ = (⟨35382727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n991_0_0j0
  · exact n991_0_0j1
  · exact n991_0_0j2
  · exact n991_0_0j3
  · exact n991_0_0j4
  · exact n991_0_0j5
  · exact n991_0_0j6
  · exact n991_0_0j7
  · exact n991_0_0j8
  · exact n991_0_0j9
  · exact n991_0_0j10

theorem replayPart30 : CoversIndices AtomReplayed 960 992 := by
  refine coversIndices_of_fin (P := AtomReplayed) 960 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay960
  · intro h
    exact atomReplay961
  · intro h
    exact atomReplay962
  · intro h
    exact atomReplay963
  · intro h
    exact atomReplay964
  · intro h
    exact atomReplay965
  · intro h
    exact atomReplay966
  · intro h
    exact atomReplay967
  · intro h
    exact atomReplay968
  · intro h
    exact atomReplay969
  · intro h
    exact atomReplay970
  · intro h
    exact atomReplay971
  · intro h
    exact atomReplay972
  · intro h
    exact atomReplay973
  · intro h
    exact atomReplay974
  · intro h
    exact atomReplay975
  · intro h
    exact atomReplay976
  · intro h
    exact atomReplay977
  · intro h
    exact atomReplay978
  · intro h
    exact atomReplay979
  · intro h
    exact atomReplay980
  · intro h
    exact atomReplay981
  · intro h
    exact atomReplay982
  · intro h
    exact atomReplay983
  · intro h
    exact atomReplay984
  · intro h
    exact atomReplay985
  · intro h
    exact atomReplay986
  · intro h
    exact atomReplay987
  · intro h
    exact atomReplay988
  · intro h
    exact atomReplay989
  · intro h
    exact atomReplay990
  · intro h
    exact atomReplay991
end Frankl.CertificateFeature
