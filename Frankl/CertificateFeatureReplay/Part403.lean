import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part403
import Frankl.CertificateFeatureReplay.Part401
import Frankl.CertificateActiveSets.Part036
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part020
import Frankl.CertificateDerivativeRegions.Part039
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12896_0_0j0 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t0
private theorem n12896_0_0j1 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t1
private theorem n12896_0_0j2 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t2
private theorem n12896_0_0j3 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t3
private theorem n12896_0_0j5 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t5
private theorem n12896_0_0j6 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12896_0_0v (fun _ => activeSpan144) n12896_0_0t6
private theorem n12896_0_0j7 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t7
private theorem n12896_0_0j8 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t8
private theorem n12896_0_0j9 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12896_0_0v (by simp) n12896_0_0t9
private theorem n12896_0_0j4 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12896_valid endpointValue12897_valid endpointPass12896_4
private theorem n12896_0_0j10 : SpanFeatureComponent (atomOwner ⟨12896,by decide⟩) 144 (⟨977,1350,by decide,by decide⟩ : ℚ) (⟨64034767,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12896_valid endpointValue12897_valid endpointPass12896_10
theorem atomReplay12896 : Numerics.SpanFeatureBounds (atomOwner ⟨12896,by decide⟩) (atomSpan ⟨12896,by decide⟩) (atomLeft ⟨12896,by decide⟩) (atomRight ⟨12896,by decide⟩) := by
  have hs : atomSpan ⟨12896,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12896,by decide⟩ = (⟨977,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12896,by decide⟩ = (⟨64034767,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12896_0_0j0
  · exact n12896_0_0j1
  · exact n12896_0_0j2
  · exact n12896_0_0j3
  · exact n12896_0_0j4
  · exact n12896_0_0j5
  · exact n12896_0_0j6
  · exact n12896_0_0j7
  · exact n12896_0_0j8
  · exact n12896_0_0j9
  · exact n12896_0_0j10
private theorem n12897_0_0j0 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t0
private theorem n12897_0_0j1 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t1
private theorem n12897_0_0j2 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t2
private theorem n12897_0_0j3 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t3
private theorem n12897_0_0j5 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t5
private theorem n12897_0_0j6 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12897_0_0v (fun _ => activeSpan144) n12897_0_0t6
private theorem n12897_0_0j7 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t7
private theorem n12897_0_0j8 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t8
private theorem n12897_0_0j9 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12897_0_0v (by simp) n12897_0_0t9
private theorem n12897_0_0j4 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12897_valid endpointValue12898_valid endpointPass12897_4
private theorem n12897_0_0j10 : SpanFeatureComponent (atomOwner ⟨12897,by decide⟩) 144 (⟨64034767,88473600,by decide,by decide⟩ : ℚ) (⟨59297,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12897_valid endpointValue12898_valid endpointPass12897_10
theorem atomReplay12897 : Numerics.SpanFeatureBounds (atomOwner ⟨12897,by decide⟩) (atomSpan ⟨12897,by decide⟩) (atomLeft ⟨12897,by decide⟩) (atomRight ⟨12897,by decide⟩) := by
  have hs : atomSpan ⟨12897,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12897,by decide⟩ = (⟨64034767,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12897,by decide⟩ = (⟨59297,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12897_0_0j0
  · exact n12897_0_0j1
  · exact n12897_0_0j2
  · exact n12897_0_0j3
  · exact n12897_0_0j4
  · exact n12897_0_0j5
  · exact n12897_0_0j6
  · exact n12897_0_0j7
  · exact n12897_0_0j8
  · exact n12897_0_0j9
  · exact n12897_0_0j10
private theorem n12898_0_0j0 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t0
private theorem n12898_0_0j1 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t1
private theorem n12898_0_0j2 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t2
private theorem n12898_0_0j3 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t3
private theorem n12898_0_0j5 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t5
private theorem n12898_0_0j6 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12898_0_0v (fun _ => activeSpan144) n12898_0_0t6
private theorem n12898_0_0j7 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t7
private theorem n12898_0_0j8 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t8
private theorem n12898_0_0j9 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12898_0_0v (by simp) n12898_0_0t9
private theorem n12898_0_0j4 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12898_valid endpointValue12899_valid endpointPass12898_4
private theorem n12898_0_0j10 : SpanFeatureComponent (atomOwner ⟨12898,by decide⟩) 144 (⟨59297,81920,by decide,by decide⟩ : ℚ) (⟨12809329,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12898_valid endpointValue12899_valid endpointPass12898_10
theorem atomReplay12898 : Numerics.SpanFeatureBounds (atomOwner ⟨12898,by decide⟩) (atomSpan ⟨12898,by decide⟩) (atomLeft ⟨12898,by decide⟩) (atomRight ⟨12898,by decide⟩) := by
  have hs : atomSpan ⟨12898,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12898,by decide⟩ = (⟨59297,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12898,by decide⟩ = (⟨12809329,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12898_0_0j0
  · exact n12898_0_0j1
  · exact n12898_0_0j2
  · exact n12898_0_0j3
  · exact n12898_0_0j4
  · exact n12898_0_0j5
  · exact n12898_0_0j6
  · exact n12898_0_0j7
  · exact n12898_0_0j8
  · exact n12898_0_0j9
  · exact n12898_0_0j10
private theorem n12899_0_0j0 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t0
private theorem n12899_0_0j1 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t1
private theorem n12899_0_0j2 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t2
private theorem n12899_0_0j3 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t3
private theorem n12899_0_0j5 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t5
private theorem n12899_0_0j6 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12899_0_0v (fun _ => activeSpan144) n12899_0_0t6
private theorem n12899_0_0j7 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t7
private theorem n12899_0_0j8 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t8
private theorem n12899_0_0j9 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12899_0_0v (by simp) n12899_0_0t9
private theorem n12899_0_0j4 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12899_valid endpointValue12900_valid endpointPass12899_4
private theorem n12899_0_0j10 : SpanFeatureComponent (atomOwner ⟨12899,by decide⟩) 144 (⟨12809329,17694720,by decide,by decide⟩ : ℚ) (⟨1000819,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12899_valid endpointValue12900_valid endpointPass12899_10
theorem atomReplay12899 : Numerics.SpanFeatureBounds (atomOwner ⟨12899,by decide⟩) (atomSpan ⟨12899,by decide⟩) (atomLeft ⟨12899,by decide⟩) (atomRight ⟨12899,by decide⟩) := by
  have hs : atomSpan ⟨12899,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12899,by decide⟩ = (⟨12809329,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12899,by decide⟩ = (⟨1000819,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12899_0_0j0
  · exact n12899_0_0j1
  · exact n12899_0_0j2
  · exact n12899_0_0j3
  · exact n12899_0_0j4
  · exact n12899_0_0j5
  · exact n12899_0_0j6
  · exact n12899_0_0j7
  · exact n12899_0_0j8
  · exact n12899_0_0j9
  · exact n12899_0_0j10
private theorem n12900_0_0j0 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t0
private theorem n12900_0_0j1 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t1
private theorem n12900_0_0j2 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t2
private theorem n12900_0_0j3 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t3
private theorem n12900_0_0j5 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t5
private theorem n12900_0_0j6 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12900_0_0v (fun _ => activeSpan144) n12900_0_0t6
private theorem n12900_0_0j7 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t7
private theorem n12900_0_0j8 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t8
private theorem n12900_0_0j9 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12900_0_0v (by simp) n12900_0_0t9
private theorem n12900_0_0j4 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12900_valid endpointValue12901_valid endpointPass12900_4
private theorem n12900_0_0j10 : SpanFeatureComponent (atomOwner ⟨12900,by decide⟩) 144 (⟨1000819,1382400,by decide,by decide⟩ : ℚ) (⟨2372521,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12900_valid endpointValue12901_valid endpointPass12900_10
theorem atomReplay12900 : Numerics.SpanFeatureBounds (atomOwner ⟨12900,by decide⟩) (atomSpan ⟨12900,by decide⟩) (atomLeft ⟨12900,by decide⟩) (atomRight ⟨12900,by decide⟩) := by
  have hs : atomSpan ⟨12900,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12900,by decide⟩ = (⟨1000819,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12900,by decide⟩ = (⟨2372521,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12900_0_0j0
  · exact n12900_0_0j1
  · exact n12900_0_0j2
  · exact n12900_0_0j3
  · exact n12900_0_0j4
  · exact n12900_0_0j5
  · exact n12900_0_0j6
  · exact n12900_0_0j7
  · exact n12900_0_0j8
  · exact n12900_0_0j9
  · exact n12900_0_0j10
private theorem n12901_0_0j0 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t0
private theorem n12901_0_0j1 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t1
private theorem n12901_0_0j2 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t2
private theorem n12901_0_0j3 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t3
private theorem n12901_0_0j5 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t5
private theorem n12901_0_0j6 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12901_0_0v (fun _ => activeSpan144) n12901_0_0t6
private theorem n12901_0_0j7 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t7
private theorem n12901_0_0j8 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t8
private theorem n12901_0_0j9 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12901_0_0v (by simp) n12901_0_0t9
private theorem n12901_0_0j4 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12901_valid endpointValue12902_valid endpointPass12901_4
private theorem n12901_0_0j10 : SpanFeatureComponent (atomOwner ⟨12901,by decide⟩) 144 (⟨2372521,3276800,by decide,by decide⟩ : ℚ) (⟨8007949,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12901_valid endpointValue12902_valid endpointPass12901_10
theorem atomReplay12901 : Numerics.SpanFeatureBounds (atomOwner ⟨12901,by decide⟩) (atomSpan ⟨12901,by decide⟩) (atomLeft ⟨12901,by decide⟩) (atomRight ⟨12901,by decide⟩) := by
  have hs : atomSpan ⟨12901,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12901,by decide⟩ = (⟨2372521,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12901,by decide⟩ = (⟨8007949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12901_0_0j0
  · exact n12901_0_0j1
  · exact n12901_0_0j2
  · exact n12901_0_0j3
  · exact n12901_0_0j4
  · exact n12901_0_0j5
  · exact n12901_0_0j6
  · exact n12901_0_0j7
  · exact n12901_0_0j8
  · exact n12901_0_0j9
  · exact n12901_0_0j10
private theorem n12902_0_0j0 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t0
private theorem n12902_0_0j1 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t1
private theorem n12902_0_0j2 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t2
private theorem n12902_0_0j3 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t3
private theorem n12902_0_0j5 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t5
private theorem n12902_0_0j6 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12902_0_0v (fun _ => activeSpan144) n12902_0_0t6
private theorem n12902_0_0j7 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t7
private theorem n12902_0_0j8 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t8
private theorem n12902_0_0j9 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12902_0_0v (by simp) n12902_0_0t9
private theorem n12902_0_0j4 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12902_valid endpointValue12903_valid endpointPass12902_4
private theorem n12902_0_0j10 : SpanFeatureComponent (atomOwner ⟨12902,by decide⟩) 144 (⟨8007949,11059200,by decide,by decide⟩ : ℚ) (⟨12813797,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12902_valid endpointValue12903_valid endpointPass12902_10
theorem atomReplay12902 : Numerics.SpanFeatureBounds (atomOwner ⟨12902,by decide⟩) (atomSpan ⟨12902,by decide⟩) (atomLeft ⟨12902,by decide⟩) (atomRight ⟨12902,by decide⟩) := by
  have hs : atomSpan ⟨12902,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12902,by decide⟩ = (⟨8007949,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12902,by decide⟩ = (⟨12813797,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12902_0_0j0
  · exact n12902_0_0j1
  · exact n12902_0_0j2
  · exact n12902_0_0j3
  · exact n12902_0_0j4
  · exact n12902_0_0j5
  · exact n12902_0_0j6
  · exact n12902_0_0j7
  · exact n12902_0_0j8
  · exact n12902_0_0j9
  · exact n12902_0_0j10
private theorem n12903_0_0j0 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t0
private theorem n12903_0_0j1 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t1
private theorem n12903_0_0j2 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t2
private theorem n12903_0_0j3 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t3
private theorem n12903_0_0j5 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t5
private theorem n12903_0_0j6 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12903_0_0v (fun _ => activeSpan144) n12903_0_0t6
private theorem n12903_0_0j7 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t7
private theorem n12903_0_0j8 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t8
private theorem n12903_0_0j9 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12903_0_0v (by simp) n12903_0_0t9
private theorem n12903_0_0j4 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12903_valid endpointValue12904_valid endpointPass12903_4
private theorem n12903_0_0j10 : SpanFeatureComponent (atomOwner ⟨12903,by decide⟩) 144 (⟨12813797,17694720,by decide,by decide⟩ : ℚ) (⟨927,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12903_valid endpointValue12904_valid endpointPass12903_10
theorem atomReplay12903 : Numerics.SpanFeatureBounds (atomOwner ⟨12903,by decide⟩) (atomSpan ⟨12903,by decide⟩) (atomLeft ⟨12903,by decide⟩) (atomRight ⟨12903,by decide⟩) := by
  have hs : atomSpan ⟨12903,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12903,by decide⟩ = (⟨12813797,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12903,by decide⟩ = (⟨927,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12903_0_0j0
  · exact n12903_0_0j1
  · exact n12903_0_0j2
  · exact n12903_0_0j3
  · exact n12903_0_0j4
  · exact n12903_0_0j5
  · exact n12903_0_0j6
  · exact n12903_0_0j7
  · exact n12903_0_0j8
  · exact n12903_0_0j9
  · exact n12903_0_0j10
private theorem n12904_0_0j0 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t0
private theorem n12904_0_0j1 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t1
private theorem n12904_0_0j2 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t2
private theorem n12904_0_0j3 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t3
private theorem n12904_0_0j5 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t5
private theorem n12904_0_0j6 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12904_0_0v (fun _ => activeSpan144) n12904_0_0t6
private theorem n12904_0_0j7 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t7
private theorem n12904_0_0j8 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t8
private theorem n12904_0_0j9 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12904_0_0v (by simp) n12904_0_0t9
private theorem n12904_0_0j4 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12904_valid endpointValue12905_valid endpointPass12904_4
private theorem n12904_0_0j10 : SpanFeatureComponent (atomOwner ⟨12904,by decide⟩) 144 (⟨927,1280,by decide,by decide⟩ : ℚ) (⟨64079351,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12904_valid endpointValue12905_valid endpointPass12904_10
theorem atomReplay12904 : Numerics.SpanFeatureBounds (atomOwner ⟨12904,by decide⟩) (atomSpan ⟨12904,by decide⟩) (atomLeft ⟨12904,by decide⟩) (atomRight ⟨12904,by decide⟩) := by
  have hs : atomSpan ⟨12904,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12904,by decide⟩ = (⟨927,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12904,by decide⟩ = (⟨64079351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12904_0_0j0
  · exact n12904_0_0j1
  · exact n12904_0_0j2
  · exact n12904_0_0j3
  · exact n12904_0_0j4
  · exact n12904_0_0j5
  · exact n12904_0_0j6
  · exact n12904_0_0j7
  · exact n12904_0_0j8
  · exact n12904_0_0j9
  · exact n12904_0_0j10
private theorem n12905_0_0j0 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t0
private theorem n12905_0_0j1 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t1
private theorem n12905_0_0j2 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t2
private theorem n12905_0_0j3 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t3
private theorem n12905_0_0j5 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t5
private theorem n12905_0_0j6 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12905_0_0v (fun _ => activeSpan144) n12905_0_0t6
private theorem n12905_0_0j7 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t7
private theorem n12905_0_0j8 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t8
private theorem n12905_0_0j9 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12905_0_0v (by simp) n12905_0_0t9
private theorem n12905_0_0j4 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12905_valid endpointValue12906_valid endpointPass12905_4
private theorem n12905_0_0j10 : SpanFeatureComponent (atomOwner ⟨12905,by decide⟩) 144 (⟨64079351,88473600,by decide,by decide⟩ : ℚ) (⟨8010539,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12905_valid endpointValue12906_valid endpointPass12905_10
theorem atomReplay12905 : Numerics.SpanFeatureBounds (atomOwner ⟨12905,by decide⟩) (atomSpan ⟨12905,by decide⟩) (atomLeft ⟨12905,by decide⟩) (atomRight ⟨12905,by decide⟩) := by
  have hs : atomSpan ⟨12905,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12905,by decide⟩ = (⟨64079351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12905,by decide⟩ = (⟨8010539,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12905_0_0j0
  · exact n12905_0_0j1
  · exact n12905_0_0j2
  · exact n12905_0_0j3
  · exact n12905_0_0j4
  · exact n12905_0_0j5
  · exact n12905_0_0j6
  · exact n12905_0_0j7
  · exact n12905_0_0j8
  · exact n12905_0_0j9
  · exact n12905_0_0j10
private theorem n12906_0_0j0 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t0
private theorem n12906_0_0j1 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t1
private theorem n12906_0_0j2 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t2
private theorem n12906_0_0j3 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t3
private theorem n12906_0_0j5 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t5
private theorem n12906_0_0j6 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12906_0_0v (fun _ => activeSpan144) n12906_0_0t6
private theorem n12906_0_0j7 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t7
private theorem n12906_0_0j8 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t8
private theorem n12906_0_0j9 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12906_0_0v (by simp) n12906_0_0t9
private theorem n12906_0_0j4 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12906_valid endpointValue12907_valid endpointPass12906_4
private theorem n12906_0_0j10 : SpanFeatureComponent (atomOwner ⟨12906,by decide⟩) 144 (⟨8010539,11059200,by decide,by decide⟩ : ℚ) (⟨200293,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12906_valid endpointValue12907_valid endpointPass12906_10
theorem atomReplay12906 : Numerics.SpanFeatureBounds (atomOwner ⟨12906,by decide⟩) (atomSpan ⟨12906,by decide⟩) (atomLeft ⟨12906,by decide⟩) (atomRight ⟨12906,by decide⟩) := by
  have hs : atomSpan ⟨12906,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12906,by decide⟩ = (⟨8010539,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12906,by decide⟩ = (⟨200293,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12906_0_0j0
  · exact n12906_0_0j1
  · exact n12906_0_0j2
  · exact n12906_0_0j3
  · exact n12906_0_0j4
  · exact n12906_0_0j5
  · exact n12906_0_0j6
  · exact n12906_0_0j7
  · exact n12906_0_0j8
  · exact n12906_0_0j9
  · exact n12906_0_0j10
private theorem n12907_0_0j0 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t0
private theorem n12907_0_0j1 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t1
private theorem n12907_0_0j2 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t2
private theorem n12907_0_0j3 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t3
private theorem n12907_0_0j5 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t5
private theorem n12907_0_0j6 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12907_0_0v (fun _ => activeSpan144) n12907_0_0t6
private theorem n12907_0_0j7 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t7
private theorem n12907_0_0j8 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t8
private theorem n12907_0_0j9 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12907_0_0v (by simp) n12907_0_0t9
private theorem n12907_0_0j4 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12907_valid endpointValue12908_valid endpointPass12907_4
private theorem n12907_0_0j10 : SpanFeatureComponent (atomOwner ⟨12907,by decide⟩) 144 (⟨200293,276480,by decide,by decide⟩ : ℚ) (⟨296771,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12907_valid endpointValue12908_valid endpointPass12907_10
theorem atomReplay12907 : Numerics.SpanFeatureBounds (atomOwner ⟨12907,by decide⟩) (atomSpan ⟨12907,by decide⟩) (atomLeft ⟨12907,by decide⟩) (atomRight ⟨12907,by decide⟩) := by
  have hs : atomSpan ⟨12907,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12907,by decide⟩ = (⟨200293,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12907,by decide⟩ = (⟨296771,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12907_0_0j0
  · exact n12907_0_0j1
  · exact n12907_0_0j2
  · exact n12907_0_0j3
  · exact n12907_0_0j4
  · exact n12907_0_0j5
  · exact n12907_0_0j6
  · exact n12907_0_0j7
  · exact n12907_0_0j8
  · exact n12907_0_0j9
  · exact n12907_0_0j10
private theorem n12908_0_0j0 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t0
private theorem n12908_0_0j1 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t1
private theorem n12908_0_0j2 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t2
private theorem n12908_0_0j3 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t3
private theorem n12908_0_0j5 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t5
private theorem n12908_0_0j6 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12908_0_0v (fun _ => activeSpan144) n12908_0_0t6
private theorem n12908_0_0j7 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t7
private theorem n12908_0_0j8 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t8
private theorem n12908_0_0j9 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12908_0_0v (by simp) n12908_0_0t9
private theorem n12908_0_0j4 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12908_valid endpointValue12909_valid endpointPass12908_4
private theorem n12908_0_0j10 : SpanFeatureComponent (atomOwner ⟨12908,by decide⟩) 144 (⟨296771,409600,by decide,by decide⟩ : ℚ) (⟨3913,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12908_valid endpointValue12909_valid endpointPass12908_10
theorem atomReplay12908 : Numerics.SpanFeatureBounds (atomOwner ⟨12908,by decide⟩) (atomSpan ⟨12908,by decide⟩) (atomLeft ⟨12908,by decide⟩) (atomRight ⟨12908,by decide⟩) := by
  have hs : atomSpan ⟨12908,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12908,by decide⟩ = (⟨296771,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12908,by decide⟩ = (⟨3913,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12908_0_0j0
  · exact n12908_0_0j1
  · exact n12908_0_0j2
  · exact n12908_0_0j3
  · exact n12908_0_0j4
  · exact n12908_0_0j5
  · exact n12908_0_0j6
  · exact n12908_0_0j7
  · exact n12908_0_0j8
  · exact n12908_0_0j9
  · exact n12908_0_0j10
private theorem n12909_0_0j0 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t0
private theorem n12909_0_0j1 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t1
private theorem n12909_0_0j2 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t2
private theorem n12909_0_0j3 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t3
private theorem n12909_0_0j5 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t5
private theorem n12909_0_0j6 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12909_0_0v (fun _ => activeSpan144) n12909_0_0t6
private theorem n12909_0_0j7 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t7
private theorem n12909_0_0j8 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t8
private theorem n12909_0_0j9 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12909_0_0v (by simp) n12909_0_0t9
private theorem n12909_0_0j4 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12909_valid endpointValue12910_valid endpointPass12909_4
private theorem n12909_0_0j10 : SpanFeatureComponent (atomOwner ⟨12909,by decide⟩) 144 (⟨3913,5400,by decide,by decide⟩ : ℚ) (⟨1602947,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12909_valid endpointValue12910_valid endpointPass12909_10
theorem atomReplay12909 : Numerics.SpanFeatureBounds (atomOwner ⟨12909,by decide⟩) (atomSpan ⟨12909,by decide⟩) (atomLeft ⟨12909,by decide⟩) (atomRight ⟨12909,by decide⟩) := by
  have hs : atomSpan ⟨12909,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12909,by decide⟩ = (⟨3913,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12909,by decide⟩ = (⟨1602947,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12909_0_0j0
  · exact n12909_0_0j1
  · exact n12909_0_0j2
  · exact n12909_0_0j3
  · exact n12909_0_0j4
  · exact n12909_0_0j5
  · exact n12909_0_0j6
  · exact n12909_0_0j7
  · exact n12909_0_0j8
  · exact n12909_0_0j9
  · exact n12909_0_0j10
private theorem n12910_0_0j0 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t0
private theorem n12910_0_0j1 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t1
private theorem n12910_0_0j2 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t2
private theorem n12910_0_0j3 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t3
private theorem n12910_0_0j5 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t5
private theorem n12910_0_0j6 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12910_0_0v (fun _ => activeSpan144) n12910_0_0t6
private theorem n12910_0_0j7 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t7
private theorem n12910_0_0j8 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t8
private theorem n12910_0_0j9 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12910_0_0v (by simp) n12910_0_0t9
private theorem n12910_0_0j4 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12910_valid endpointValue12911_valid endpointPass12910_4
private theorem n12910_0_0j10 : SpanFeatureComponent (atomOwner ⟨12910,by decide⟩) 144 (⟨1602947,2211840,by decide,by decide⟩ : ℚ) (⟨37109,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12910_valid endpointValue12911_valid endpointPass12910_10
theorem atomReplay12910 : Numerics.SpanFeatureBounds (atomOwner ⟨12910,by decide⟩) (atomSpan ⟨12910,by decide⟩) (atomLeft ⟨12910,by decide⟩) (atomRight ⟨12910,by decide⟩) := by
  have hs : atomSpan ⟨12910,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12910,by decide⟩ = (⟨1602947,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12910,by decide⟩ = (⟨37109,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12910_0_0j0
  · exact n12910_0_0j1
  · exact n12910_0_0j2
  · exact n12910_0_0j3
  · exact n12910_0_0j4
  · exact n12910_0_0j5
  · exact n12910_0_0j6
  · exact n12910_0_0j7
  · exact n12910_0_0j8
  · exact n12910_0_0j9
  · exact n12910_0_0j10
private theorem n12911_0_0j0 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t0
private theorem n12911_0_0j1 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t1
private theorem n12911_0_0j2 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t2
private theorem n12911_0_0j3 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t3
private theorem n12911_0_0j5 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t5
private theorem n12911_0_0j6 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12911_0_0v (fun _ => activeSpan144) n12911_0_0t6
private theorem n12911_0_0j7 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t7
private theorem n12911_0_0j8 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t8
private theorem n12911_0_0j9 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12911_0_0v (by simp) n12911_0_0t9
private theorem n12911_0_0j4 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12911_valid endpointValue12912_valid endpointPass12911_4
private theorem n12911_0_0j10 : SpanFeatureComponent (atomOwner ⟨12911,by decide⟩) 144 (⟨37109,51200,by decide,by decide⟩ : ℚ) (⟨125263,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12911_valid endpointValue12912_valid endpointPass12911_10
theorem atomReplay12911 : Numerics.SpanFeatureBounds (atomOwner ⟨12911,by decide⟩) (atomSpan ⟨12911,by decide⟩) (atomLeft ⟨12911,by decide⟩) (atomRight ⟨12911,by decide⟩) := by
  have hs : atomSpan ⟨12911,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12911,by decide⟩ = (⟨37109,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12911,by decide⟩ = (⟨125263,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12911_0_0j0
  · exact n12911_0_0j1
  · exact n12911_0_0j2
  · exact n12911_0_0j3
  · exact n12911_0_0j4
  · exact n12911_0_0j5
  · exact n12911_0_0j6
  · exact n12911_0_0j7
  · exact n12911_0_0j8
  · exact n12911_0_0j9
  · exact n12911_0_0j10
private theorem n12912_0_0j0 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t0
private theorem n12912_0_0j1 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t1
private theorem n12912_0_0j2 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t2
private theorem n12912_0_0j3 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t3
private theorem n12912_0_0j5 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t5
private theorem n12912_0_0j6 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes144) n12912_0_0v (fun _ => activeSpan144) n12912_0_0t6
private theorem n12912_0_0j7 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t7
private theorem n12912_0_0j8 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t8
private theorem n12912_0_0j9 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12912_0_0v (by simp) n12912_0_0t9
private theorem n12912_0_0j4 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion159.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12912_valid endpointValue12913_valid endpointPass12912_4
private theorem n12912_0_0j10 : SpanFeatureComponent (atomOwner ⟨12912,by decide⟩) 144 (⟨125263,172800,by decide,by decide⟩ : ℚ) (⟨29,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion312.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12912_valid endpointValue12913_valid endpointPass12912_10
theorem atomReplay12912 : Numerics.SpanFeatureBounds (atomOwner ⟨12912,by decide⟩) (atomSpan ⟨12912,by decide⟩) (atomLeft ⟨12912,by decide⟩) (atomRight ⟨12912,by decide⟩) := by
  have hs : atomSpan ⟨12912,by decide⟩ = 144 := by decide +kernel
  have hl : atomLeft ⟨12912,by decide⟩ = (⟨125263,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12912,by decide⟩ = (⟨29,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12912_0_0j0
  · exact n12912_0_0j1
  · exact n12912_0_0j2
  · exact n12912_0_0j3
  · exact n12912_0_0j4
  · exact n12912_0_0j5
  · exact n12912_0_0j6
  · exact n12912_0_0j7
  · exact n12912_0_0j8
  · exact n12912_0_0j9
  · exact n12912_0_0j10
private theorem n12913_0_0j0 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t0
private theorem n12913_0_0j1 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t1
private theorem n12913_0_0j2 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t2
private theorem n12913_0_0j3 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t3
private theorem n12913_0_0j5 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t5
private theorem n12913_0_0j6 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12913_0_0v (fun _ => activeSpan145) n12913_0_0t6
private theorem n12913_0_0j7 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t7
private theorem n12913_0_0j8 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t8
private theorem n12913_0_0j9 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12913_0_0v (by simp) n12913_0_0t9
private theorem n12913_0_0j4 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12913_valid endpointValue12914_valid endpointPass12913_4
private theorem n12913_0_0j10 : SpanFeatureComponent (atomOwner ⟨12913,by decide⟩) 145 (⟨29,40,by decide,by decide⟩ : ℚ) (⟨125297,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12913_valid endpointValue12914_valid endpointPass12913_10
theorem atomReplay12913 : Numerics.SpanFeatureBounds (atomOwner ⟨12913,by decide⟩) (atomSpan ⟨12913,by decide⟩) (atomLeft ⟨12913,by decide⟩) (atomRight ⟨12913,by decide⟩) := by
  have hs : atomSpan ⟨12913,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12913,by decide⟩ = (⟨29,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12913,by decide⟩ = (⟨125297,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12913_0_0j0
  · exact n12913_0_0j1
  · exact n12913_0_0j2
  · exact n12913_0_0j3
  · exact n12913_0_0j4
  · exact n12913_0_0j5
  · exact n12913_0_0j6
  · exact n12913_0_0j7
  · exact n12913_0_0j8
  · exact n12913_0_0j9
  · exact n12913_0_0j10
private theorem n12914_0_0j0 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t0
private theorem n12914_0_0j1 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t1
private theorem n12914_0_0j2 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t2
private theorem n12914_0_0j3 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t3
private theorem n12914_0_0j5 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t5
private theorem n12914_0_0j6 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12914_0_0v (fun _ => activeSpan145) n12914_0_0t6
private theorem n12914_0_0j7 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t7
private theorem n12914_0_0j8 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t8
private theorem n12914_0_0j9 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12914_0_0v (by simp) n12914_0_0t9
private theorem n12914_0_0j4 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12914_valid endpointValue12915_valid endpointPass12914_4
private theorem n12914_0_0j10 : SpanFeatureComponent (atomOwner ⟨12914,by decide⟩) 145 (⟨125297,172800,by decide,by decide⟩ : ℚ) (⟨37131,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12914_valid endpointValue12915_valid endpointPass12914_10
theorem atomReplay12914 : Numerics.SpanFeatureBounds (atomOwner ⟨12914,by decide⟩) (atomSpan ⟨12914,by decide⟩) (atomLeft ⟨12914,by decide⟩) (atomRight ⟨12914,by decide⟩) := by
  have hs : atomSpan ⟨12914,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12914,by decide⟩ = (⟨125297,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12914,by decide⟩ = (⟨37131,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12914_0_0j0
  · exact n12914_0_0j1
  · exact n12914_0_0j2
  · exact n12914_0_0j3
  · exact n12914_0_0j4
  · exact n12914_0_0j5
  · exact n12914_0_0j6
  · exact n12914_0_0j7
  · exact n12914_0_0j8
  · exact n12914_0_0j9
  · exact n12914_0_0j10
private theorem n12915_0_0j0 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t0
private theorem n12915_0_0j1 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t1
private theorem n12915_0_0j2 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t2
private theorem n12915_0_0j3 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t3
private theorem n12915_0_0j5 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t5
private theorem n12915_0_0j6 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12915_0_0v (fun _ => activeSpan145) n12915_0_0t6
private theorem n12915_0_0j7 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t7
private theorem n12915_0_0j8 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t8
private theorem n12915_0_0j9 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12915_0_0v (by simp) n12915_0_0t9
private theorem n12915_0_0j4 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12915_valid endpointValue12916_valid endpointPass12915_4
private theorem n12915_0_0j10 : SpanFeatureComponent (atomOwner ⟨12915,by decide⟩) 145 (⟨37131,51200,by decide,by decide⟩ : ℚ) (⟨1604221,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12915_valid endpointValue12916_valid endpointPass12915_10
theorem atomReplay12915 : Numerics.SpanFeatureBounds (atomOwner ⟨12915,by decide⟩) (atomSpan ⟨12915,by decide⟩) (atomLeft ⟨12915,by decide⟩) (atomRight ⟨12915,by decide⟩) := by
  have hs : atomSpan ⟨12915,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12915,by decide⟩ = (⟨37131,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12915,by decide⟩ = (⟨1604221,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12915_0_0j0
  · exact n12915_0_0j1
  · exact n12915_0_0j2
  · exact n12915_0_0j3
  · exact n12915_0_0j4
  · exact n12915_0_0j5
  · exact n12915_0_0j6
  · exact n12915_0_0j7
  · exact n12915_0_0j8
  · exact n12915_0_0j9
  · exact n12915_0_0j10
private theorem n12916_0_0j0 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t0
private theorem n12916_0_0j1 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t1
private theorem n12916_0_0j2 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t2
private theorem n12916_0_0j3 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t3
private theorem n12916_0_0j5 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t5
private theorem n12916_0_0j6 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12916_0_0v (fun _ => activeSpan145) n12916_0_0t6
private theorem n12916_0_0j7 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t7
private theorem n12916_0_0j8 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t8
private theorem n12916_0_0j9 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12916_0_0v (by simp) n12916_0_0t9
private theorem n12916_0_0j4 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12916_valid endpointValue12917_valid endpointPass12916_4
private theorem n12916_0_0j10 : SpanFeatureComponent (atomOwner ⟨12916,by decide⟩) 145 (⟨1604221,2211840,by decide,by decide⟩ : ℚ) (⟨3917,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12916_valid endpointValue12917_valid endpointPass12916_10
theorem atomReplay12916 : Numerics.SpanFeatureBounds (atomOwner ⟨12916,by decide⟩) (atomSpan ⟨12916,by decide⟩) (atomLeft ⟨12916,by decide⟩) (atomRight ⟨12916,by decide⟩) := by
  have hs : atomSpan ⟨12916,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12916,by decide⟩ = (⟨1604221,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12916,by decide⟩ = (⟨3917,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12916_0_0j0
  · exact n12916_0_0j1
  · exact n12916_0_0j2
  · exact n12916_0_0j3
  · exact n12916_0_0j4
  · exact n12916_0_0j5
  · exact n12916_0_0j6
  · exact n12916_0_0j7
  · exact n12916_0_0j8
  · exact n12916_0_0j9
  · exact n12916_0_0j10
private theorem n12917_0_0j0 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t0
private theorem n12917_0_0j1 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t1
private theorem n12917_0_0j2 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t2
private theorem n12917_0_0j3 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t3
private theorem n12917_0_0j5 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t5
private theorem n12917_0_0j6 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12917_0_0v (fun _ => activeSpan145) n12917_0_0t6
private theorem n12917_0_0j7 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t7
private theorem n12917_0_0j8 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t8
private theorem n12917_0_0j9 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12917_0_0v (by simp) n12917_0_0t9
private theorem n12917_0_0j4 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12917_valid endpointValue12918_valid endpointPass12917_4
private theorem n12917_0_0j10 : SpanFeatureComponent (atomOwner ⟨12917,by decide⟩) 145 (⟨3917,5400,by decide,by decide⟩ : ℚ) (⟨297149,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12917_valid endpointValue12918_valid endpointPass12917_10
theorem atomReplay12917 : Numerics.SpanFeatureBounds (atomOwner ⟨12917,by decide⟩) (atomSpan ⟨12917,by decide⟩) (atomLeft ⟨12917,by decide⟩) (atomRight ⟨12917,by decide⟩) := by
  have hs : atomSpan ⟨12917,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12917,by decide⟩ = (⟨3917,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12917,by decide⟩ = (⟨297149,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12917_0_0j0
  · exact n12917_0_0j1
  · exact n12917_0_0j2
  · exact n12917_0_0j3
  · exact n12917_0_0j4
  · exact n12917_0_0j5
  · exact n12917_0_0j6
  · exact n12917_0_0j7
  · exact n12917_0_0j8
  · exact n12917_0_0j9
  · exact n12917_0_0j10
private theorem n12918_0_0j0 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t0
private theorem n12918_0_0j1 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t1
private theorem n12918_0_0j2 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t2
private theorem n12918_0_0j3 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t3
private theorem n12918_0_0j5 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t5
private theorem n12918_0_0j6 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12918_0_0v (fun _ => activeSpan145) n12918_0_0t6
private theorem n12918_0_0j7 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t7
private theorem n12918_0_0j8 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t8
private theorem n12918_0_0j9 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12918_0_0v (by simp) n12918_0_0t9
private theorem n12918_0_0j4 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12918_valid endpointValue12919_valid endpointPass12918_4
private theorem n12918_0_0j10 : SpanFeatureComponent (atomOwner ⟨12918,by decide⟩) 145 (⟨297149,409600,by decide,by decide⟩ : ℚ) (⟨200603,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12918_valid endpointValue12919_valid endpointPass12918_10
theorem atomReplay12918 : Numerics.SpanFeatureBounds (atomOwner ⟨12918,by decide⟩) (atomSpan ⟨12918,by decide⟩) (atomLeft ⟨12918,by decide⟩) (atomRight ⟨12918,by decide⟩) := by
  have hs : atomSpan ⟨12918,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12918,by decide⟩ = (⟨297149,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12918,by decide⟩ = (⟨200603,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12918_0_0j0
  · exact n12918_0_0j1
  · exact n12918_0_0j2
  · exact n12918_0_0j3
  · exact n12918_0_0j4
  · exact n12918_0_0j5
  · exact n12918_0_0j6
  · exact n12918_0_0j7
  · exact n12918_0_0j8
  · exact n12918_0_0j9
  · exact n12918_0_0j10
private theorem n12919_0_0j0 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t0
private theorem n12919_0_0j1 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t1
private theorem n12919_0_0j2 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t2
private theorem n12919_0_0j3 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t3
private theorem n12919_0_0j5 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t5
private theorem n12919_0_0j6 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12919_0_0v (fun _ => activeSpan145) n12919_0_0t6
private theorem n12919_0_0j7 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t7
private theorem n12919_0_0j8 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t8
private theorem n12919_0_0j9 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12919_0_0v (by simp) n12919_0_0t9
private theorem n12919_0_0j4 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12919_valid endpointValue12920_valid endpointPass12919_4
private theorem n12919_0_0j10 : SpanFeatureComponent (atomOwner ⟨12919,by decide⟩) 145 (⟨200603,276480,by decide,by decide⟩ : ℚ) (⟨8025301,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12919_valid endpointValue12920_valid endpointPass12919_10
theorem atomReplay12919 : Numerics.SpanFeatureBounds (atomOwner ⟨12919,by decide⟩) (atomSpan ⟨12919,by decide⟩) (atomLeft ⟨12919,by decide⟩) (atomRight ⟨12919,by decide⟩) := by
  have hs : atomSpan ⟨12919,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12919,by decide⟩ = (⟨200603,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12919,by decide⟩ = (⟨8025301,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12919_0_0j0
  · exact n12919_0_0j1
  · exact n12919_0_0j2
  · exact n12919_0_0j3
  · exact n12919_0_0j4
  · exact n12919_0_0j5
  · exact n12919_0_0j6
  · exact n12919_0_0j7
  · exact n12919_0_0j8
  · exact n12919_0_0j9
  · exact n12919_0_0j10
private theorem n12920_0_0j0 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t0
private theorem n12920_0_0j1 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t1
private theorem n12920_0_0j2 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t2
private theorem n12920_0_0j3 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t3
private theorem n12920_0_0j5 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t5
private theorem n12920_0_0j6 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12920_0_0v (fun _ => activeSpan145) n12920_0_0t6
private theorem n12920_0_0j7 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t7
private theorem n12920_0_0j8 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t8
private theorem n12920_0_0j9 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12920_0_0v (by simp) n12920_0_0t9
private theorem n12920_0_0j4 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12920_valid endpointValue12921_valid endpointPass12920_4
private theorem n12920_0_0j10 : SpanFeatureComponent (atomOwner ⟨12920,by decide⟩) 145 (⟨8025301,11059200,by decide,by decide⟩ : ℚ) (⟨929,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12920_valid endpointValue12921_valid endpointPass12920_10
theorem atomReplay12920 : Numerics.SpanFeatureBounds (atomOwner ⟨12920,by decide⟩) (atomSpan ⟨12920,by decide⟩) (atomLeft ⟨12920,by decide⟩) (atomRight ⟨12920,by decide⟩) := by
  have hs : atomSpan ⟨12920,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12920,by decide⟩ = (⟨8025301,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12920,by decide⟩ = (⟨929,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12920_0_0j0
  · exact n12920_0_0j1
  · exact n12920_0_0j2
  · exact n12920_0_0j3
  · exact n12920_0_0j4
  · exact n12920_0_0j5
  · exact n12920_0_0j6
  · exact n12920_0_0j7
  · exact n12920_0_0j8
  · exact n12920_0_0j9
  · exact n12920_0_0j10
private theorem n12921_0_0j0 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t0
private theorem n12921_0_0j1 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t1
private theorem n12921_0_0j2 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t2
private theorem n12921_0_0j3 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t3
private theorem n12921_0_0j5 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t5
private theorem n12921_0_0j6 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12921_0_0v (fun _ => activeSpan145) n12921_0_0t6
private theorem n12921_0_0j7 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t7
private theorem n12921_0_0j8 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t8
private theorem n12921_0_0j9 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12921_0_0v (by simp) n12921_0_0t9
private theorem n12921_0_0j4 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12921_valid endpointValue12922_valid endpointPass12921_4
private theorem n12921_0_0j10 : SpanFeatureComponent (atomOwner ⟨12921,by decide⟩) 145 (⟨929,1280,by decide,by decide⟩ : ℚ) (⟨8027891,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12921_valid endpointValue12922_valid endpointPass12921_10
theorem atomReplay12921 : Numerics.SpanFeatureBounds (atomOwner ⟨12921,by decide⟩) (atomSpan ⟨12921,by decide⟩) (atomLeft ⟨12921,by decide⟩) (atomRight ⟨12921,by decide⟩) := by
  have hs : atomSpan ⟨12921,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12921,by decide⟩ = (⟨929,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12921,by decide⟩ = (⟨8027891,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12921_0_0j0
  · exact n12921_0_0j1
  · exact n12921_0_0j2
  · exact n12921_0_0j3
  · exact n12921_0_0j4
  · exact n12921_0_0j5
  · exact n12921_0_0j6
  · exact n12921_0_0j7
  · exact n12921_0_0j8
  · exact n12921_0_0j9
  · exact n12921_0_0j10
private theorem n12922_0_0j0 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t0
private theorem n12922_0_0j1 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t1
private theorem n12922_0_0j2 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t2
private theorem n12922_0_0j3 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t3
private theorem n12922_0_0j5 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t5
private theorem n12922_0_0j6 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12922_0_0v (fun _ => activeSpan145) n12922_0_0t6
private theorem n12922_0_0j7 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t7
private theorem n12922_0_0j8 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t8
private theorem n12922_0_0j9 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12922_0_0v (by simp) n12922_0_0t9
private theorem n12922_0_0j4 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12922_valid endpointValue12923_valid endpointPass12922_4
private theorem n12922_0_0j10 : SpanFeatureComponent (atomOwner ⟨12922,by decide⟩) 145 (⟨8027891,11059200,by decide,by decide⟩ : ℚ) (⟨1003661,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12922_valid endpointValue12923_valid endpointPass12922_10
theorem atomReplay12922 : Numerics.SpanFeatureBounds (atomOwner ⟨12922,by decide⟩) (atomSpan ⟨12922,by decide⟩) (atomLeft ⟨12922,by decide⟩) (atomRight ⟨12922,by decide⟩) := by
  have hs : atomSpan ⟨12922,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12922,by decide⟩ = (⟨8027891,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12922,by decide⟩ = (⟨1003661,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12922_0_0j0
  · exact n12922_0_0j1
  · exact n12922_0_0j2
  · exact n12922_0_0j3
  · exact n12922_0_0j4
  · exact n12922_0_0j5
  · exact n12922_0_0j6
  · exact n12922_0_0j7
  · exact n12922_0_0j8
  · exact n12922_0_0j9
  · exact n12922_0_0j10
private theorem n12923_0_0j0 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t0
private theorem n12923_0_0j1 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t1
private theorem n12923_0_0j2 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t2
private theorem n12923_0_0j3 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t3
private theorem n12923_0_0j5 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t5
private theorem n12923_0_0j6 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12923_0_0v (fun _ => activeSpan145) n12923_0_0t6
private theorem n12923_0_0j7 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t7
private theorem n12923_0_0j8 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t8
private theorem n12923_0_0j9 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12923_0_0v (by simp) n12923_0_0t9
private theorem n12923_0_0j4 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12923_valid endpointValue12924_valid endpointPass12923_4
private theorem n12923_0_0j10 : SpanFeatureComponent (atomOwner ⟨12923,by decide⟩) 145 (⟨1003661,1382400,by decide,by decide⟩ : ℚ) (⟨59487,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12923_valid endpointValue12924_valid endpointPass12923_10
theorem atomReplay12923 : Numerics.SpanFeatureBounds (atomOwner ⟨12923,by decide⟩) (atomSpan ⟨12923,by decide⟩) (atomLeft ⟨12923,by decide⟩) (atomRight ⟨12923,by decide⟩) := by
  have hs : atomSpan ⟨12923,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12923,by decide⟩ = (⟨1003661,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12923,by decide⟩ = (⟨59487,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12923_0_0j0
  · exact n12923_0_0j1
  · exact n12923_0_0j2
  · exact n12923_0_0j3
  · exact n12923_0_0j4
  · exact n12923_0_0j5
  · exact n12923_0_0j6
  · exact n12923_0_0j7
  · exact n12923_0_0j8
  · exact n12923_0_0j9
  · exact n12923_0_0j10
private theorem n12924_0_0j0 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t0
private theorem n12924_0_0j1 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t1
private theorem n12924_0_0j2 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t2
private theorem n12924_0_0j3 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t3
private theorem n12924_0_0j5 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t5
private theorem n12924_0_0j6 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12924_0_0v (fun _ => activeSpan145) n12924_0_0t6
private theorem n12924_0_0j7 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t7
private theorem n12924_0_0j8 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t8
private theorem n12924_0_0j9 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12924_0_0v (by simp) n12924_0_0t9
private theorem n12924_0_0j4 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12924_valid endpointValue12925_valid endpointPass12924_4
private theorem n12924_0_0j10 : SpanFeatureComponent (atomOwner ⟨12924,by decide⟩) 145 (⟨59487,81920,by decide,by decide⟩ : ℚ) (⟨1961,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12924_valid endpointValue12925_valid endpointPass12924_10
theorem atomReplay12924 : Numerics.SpanFeatureBounds (atomOwner ⟨12924,by decide⟩) (atomSpan ⟨12924,by decide⟩) (atomLeft ⟨12924,by decide⟩) (atomRight ⟨12924,by decide⟩) := by
  have hs : atomSpan ⟨12924,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12924,by decide⟩ = (⟨59487,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12924,by decide⟩ = (⟨1961,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12924_0_0j0
  · exact n12924_0_0j1
  · exact n12924_0_0j2
  · exact n12924_0_0j3
  · exact n12924_0_0j4
  · exact n12924_0_0j5
  · exact n12924_0_0j6
  · exact n12924_0_0j7
  · exact n12924_0_0j8
  · exact n12924_0_0j9
  · exact n12924_0_0j10
private theorem n12925_0_0j0 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t0
private theorem n12925_0_0j1 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t1
private theorem n12925_0_0j2 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t2
private theorem n12925_0_0j3 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t3
private theorem n12925_0_0j5 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t5
private theorem n12925_0_0j6 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12925_0_0v (fun _ => activeSpan145) n12925_0_0t6
private theorem n12925_0_0j7 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t7
private theorem n12925_0_0j8 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t8
private theorem n12925_0_0j9 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12925_0_0v (by simp) n12925_0_0t9
private theorem n12925_0_0j4 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12925_valid endpointValue12926_valid endpointPass12925_4
private theorem n12925_0_0j10 : SpanFeatureComponent (atomOwner ⟨12925,by decide⟩) 145 (⟨1961,2700,by decide,by decide⟩ : ℚ) (⟨1606763,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12925_valid endpointValue12926_valid endpointPass12925_10
theorem atomReplay12925 : Numerics.SpanFeatureBounds (atomOwner ⟨12925,by decide⟩) (atomSpan ⟨12925,by decide⟩) (atomLeft ⟨12925,by decide⟩) (atomRight ⟨12925,by decide⟩) := by
  have hs : atomSpan ⟨12925,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12925,by decide⟩ = (⟨1961,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12925,by decide⟩ = (⟨1606763,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12925_0_0j0
  · exact n12925_0_0j1
  · exact n12925_0_0j2
  · exact n12925_0_0j3
  · exact n12925_0_0j4
  · exact n12925_0_0j5
  · exact n12925_0_0j6
  · exact n12925_0_0j7
  · exact n12925_0_0j8
  · exact n12925_0_0j9
  · exact n12925_0_0j10
private theorem n12926_0_0j0 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t0
private theorem n12926_0_0j1 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t1
private theorem n12926_0_0j2 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t2
private theorem n12926_0_0j3 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t3
private theorem n12926_0_0j5 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t5
private theorem n12926_0_0j6 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12926_0_0v (fun _ => activeSpan145) n12926_0_0t6
private theorem n12926_0_0j7 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t7
private theorem n12926_0_0j8 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t8
private theorem n12926_0_0j9 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12926_0_0v (by simp) n12926_0_0t9
private theorem n12926_0_0j4 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12926_valid endpointValue12927_valid endpointPass12926_4
private theorem n12926_0_0j10 : SpanFeatureComponent (atomOwner ⟨12926,by decide⟩) 145 (⟨1606763,2211840,by decide,by decide⟩ : ℚ) (⟨37201,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12926_valid endpointValue12927_valid endpointPass12926_10
theorem atomReplay12926 : Numerics.SpanFeatureBounds (atomOwner ⟨12926,by decide⟩) (atomSpan ⟨12926,by decide⟩) (atomLeft ⟨12926,by decide⟩) (atomRight ⟨12926,by decide⟩) := by
  have hs : atomSpan ⟨12926,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12926,by decide⟩ = (⟨1606763,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12926,by decide⟩ = (⟨37201,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12926_0_0j0
  · exact n12926_0_0j1
  · exact n12926_0_0j2
  · exact n12926_0_0j3
  · exact n12926_0_0j4
  · exact n12926_0_0j5
  · exact n12926_0_0j6
  · exact n12926_0_0j7
  · exact n12926_0_0j8
  · exact n12926_0_0j9
  · exact n12926_0_0j10
private theorem n12927_0_0j0 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t0
private theorem n12927_0_0j1 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t1
private theorem n12927_0_0j2 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t2
private theorem n12927_0_0j3 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t3
private theorem n12927_0_0j5 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t5
private theorem n12927_0_0j6 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes145) n12927_0_0v (fun _ => activeSpan145) n12927_0_0t6
private theorem n12927_0_0j7 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t7
private theorem n12927_0_0j8 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t8
private theorem n12927_0_0j9 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12927_0_0v (by simp) n12927_0_0t9
private theorem n12927_0_0j4 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion160.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12927_valid endpointValue12928_valid endpointPass12927_4
private theorem n12927_0_0j10 : SpanFeatureComponent (atomOwner ⟨12927,by decide⟩) 145 (⟨37201,51200,by decide,by decide⟩ : ℚ) (⟨8037053,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion313.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12927_valid endpointValue12928_valid endpointPass12927_10
theorem atomReplay12927 : Numerics.SpanFeatureBounds (atomOwner ⟨12927,by decide⟩) (atomSpan ⟨12927,by decide⟩) (atomLeft ⟨12927,by decide⟩) (atomRight ⟨12927,by decide⟩) := by
  have hs : atomSpan ⟨12927,by decide⟩ = 145 := by decide +kernel
  have hl : atomLeft ⟨12927,by decide⟩ = (⟨37201,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12927,by decide⟩ = (⟨8037053,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12927_0_0j0
  · exact n12927_0_0j1
  · exact n12927_0_0j2
  · exact n12927_0_0j3
  · exact n12927_0_0j4
  · exact n12927_0_0j5
  · exact n12927_0_0j6
  · exact n12927_0_0j7
  · exact n12927_0_0j8
  · exact n12927_0_0j9
  · exact n12927_0_0j10

theorem replayPart403 : CoversIndices AtomReplayed 12896 12928 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12896 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12896
  · intro h
    exact atomReplay12897
  · intro h
    exact atomReplay12898
  · intro h
    exact atomReplay12899
  · intro h
    exact atomReplay12900
  · intro h
    exact atomReplay12901
  · intro h
    exact atomReplay12902
  · intro h
    exact atomReplay12903
  · intro h
    exact atomReplay12904
  · intro h
    exact atomReplay12905
  · intro h
    exact atomReplay12906
  · intro h
    exact atomReplay12907
  · intro h
    exact atomReplay12908
  · intro h
    exact atomReplay12909
  · intro h
    exact atomReplay12910
  · intro h
    exact atomReplay12911
  · intro h
    exact atomReplay12912
  · intro h
    exact atomReplay12913
  · intro h
    exact atomReplay12914
  · intro h
    exact atomReplay12915
  · intro h
    exact atomReplay12916
  · intro h
    exact atomReplay12917
  · intro h
    exact atomReplay12918
  · intro h
    exact atomReplay12919
  · intro h
    exact atomReplay12920
  · intro h
    exact atomReplay12921
  · intro h
    exact atomReplay12922
  · intro h
    exact atomReplay12923
  · intro h
    exact atomReplay12924
  · intro h
    exact atomReplay12925
  · intro h
    exact atomReplay12926
  · intro h
    exact atomReplay12927
end Frankl.CertificateFeature
