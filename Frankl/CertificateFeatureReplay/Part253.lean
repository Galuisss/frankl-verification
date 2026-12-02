import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part253
import Frankl.CertificateFeatureReplay.Part251
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8096_0_0j0 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t0
private theorem n8096_0_0j1 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t1
private theorem n8096_0_0j2 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t2
private theorem n8096_0_0j3 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t3
private theorem n8096_0_0j5 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t5
private theorem n8096_0_0j6 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8096_0_0v (fun _ => activeSpan133) n8096_0_0t6
private theorem n8096_0_0j7 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t7
private theorem n8096_0_0j8 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t8
private theorem n8096_0_0j9 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8096_0_0v (by simp) n8096_0_0t9
private theorem n8096_0_0j4 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8096_valid endpointValue8097_valid endpointPass8096_4
private theorem n8096_0_0j10 : SpanFeatureComponent (atomOwner ⟨8096,by decide⟩) 133 (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8096_valid endpointValue8097_valid endpointPass8096_10
theorem atomReplay8096 : Numerics.SpanFeatureBounds (atomOwner ⟨8096,by decide⟩) (atomSpan ⟨8096,by decide⟩) (atomLeft ⟨8096,by decide⟩) (atomRight ⟨8096,by decide⟩) := by
  have hs : atomSpan ⟨8096,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8096,by decide⟩ = (⟨30171894371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8096,by decide⟩ = (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8096_0_0j0
  · exact n8096_0_0j1
  · exact n8096_0_0j2
  · exact n8096_0_0j3
  · exact n8096_0_0j4
  · exact n8096_0_0j5
  · exact n8096_0_0j6
  · exact n8096_0_0j7
  · exact n8096_0_0j8
  · exact n8096_0_0j9
  · exact n8096_0_0j10
private theorem n8097_0_0j0 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t0
private theorem n8097_0_0j1 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t1
private theorem n8097_0_0j2 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t2
private theorem n8097_0_0j3 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t3
private theorem n8097_0_0j5 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t5
private theorem n8097_0_0j6 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8097_0_0v (fun _ => activeSpan133) n8097_0_0t6
private theorem n8097_0_0j7 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t7
private theorem n8097_0_0j8 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t8
private theorem n8097_0_0j9 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8097_0_0v (by simp) n8097_0_0t9
private theorem n8097_0_0j4 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8097_valid endpointValue8098_valid endpointPass8097_4
private theorem n8097_0_0j10 : SpanFeatureComponent (atomOwner ⟨8097,by decide⟩) 133 (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8097_valid endpointValue8098_valid endpointPass8097_10
theorem atomReplay8097 : Numerics.SpanFeatureBounds (atomOwner ⟨8097,by decide⟩) (atomSpan ⟨8097,by decide⟩) (atomLeft ⟨8097,by decide⟩) (atomRight ⟨8097,by decide⟩) := by
  have hs : atomSpan ⟨8097,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8097,by decide⟩ = (⟨3771533141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8097,by decide⟩ = (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8097_0_0j0
  · exact n8097_0_0j1
  · exact n8097_0_0j2
  · exact n8097_0_0j3
  · exact n8097_0_0j4
  · exact n8097_0_0j5
  · exact n8097_0_0j6
  · exact n8097_0_0j7
  · exact n8097_0_0j8
  · exact n8097_0_0j9
  · exact n8097_0_0j10
private theorem n8098_0_0j0 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t0
private theorem n8098_0_0j1 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t1
private theorem n8098_0_0j2 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t2
private theorem n8098_0_0j3 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t3
private theorem n8098_0_0j5 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t5
private theorem n8098_0_0j6 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8098_0_0v (fun _ => activeSpan133) n8098_0_0t6
private theorem n8098_0_0j7 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t7
private theorem n8098_0_0j8 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t8
private theorem n8098_0_0j9 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8098_0_0v (by simp) n8098_0_0t9
private theorem n8098_0_0j4 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8098_valid endpointValue8099_valid endpointPass8098_4
private theorem n8098_0_0j10 : SpanFeatureComponent (atomOwner ⟨8098,by decide⟩) 133 (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) (⟨58931659,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8098_valid endpointValue8099_valid endpointPass8098_10
theorem atomReplay8098 : Numerics.SpanFeatureBounds (atomOwner ⟨8098,by decide⟩) (atomSpan ⟨8098,by decide⟩) (atomLeft ⟨8098,by decide⟩) (atomRight ⟨8098,by decide⟩) := by
  have hs : atomSpan ⟨8098,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8098,by decide⟩ = (⟨1117505067,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8098,by decide⟩ = (⟨58931659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8098_0_0j0
  · exact n8098_0_0j1
  · exact n8098_0_0j2
  · exact n8098_0_0j3
  · exact n8098_0_0j4
  · exact n8098_0_0j5
  · exact n8098_0_0j6
  · exact n8098_0_0j7
  · exact n8098_0_0j8
  · exact n8098_0_0j9
  · exact n8098_0_0j10
private theorem n8099_0_0j0 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t0
private theorem n8099_0_0j1 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t1
private theorem n8099_0_0j2 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t2
private theorem n8099_0_0j3 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t3
private theorem n8099_0_0j5 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t5
private theorem n8099_0_0j6 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8099_0_0v (fun _ => activeSpan133) n8099_0_0t6
private theorem n8099_0_0j7 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t7
private theorem n8099_0_0j8 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t8
private theorem n8099_0_0j9 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8099_0_0v (by simp) n8099_0_0t9
private theorem n8099_0_0j4 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8099_valid endpointValue8100_valid endpointPass8099_4
private theorem n8099_0_0j10 : SpanFeatureComponent (atomOwner ⟨8099,by decide⟩) 133 (⟨58931659,88473600,by decide,by decide⟩ : ℚ) (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8099_valid endpointValue8100_valid endpointPass8099_10
theorem atomReplay8099 : Numerics.SpanFeatureBounds (atomOwner ⟨8099,by decide⟩) (atomSpan ⟨8099,by decide⟩) (atomLeft ⟨8099,by decide⟩) (atomRight ⟨8099,by decide⟩) := by
  have hs : atomSpan ⟨8099,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8099,by decide⟩ = (⟨58931659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8099,by decide⟩ = (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8099_0_0j0
  · exact n8099_0_0j1
  · exact n8099_0_0j2
  · exact n8099_0_0j3
  · exact n8099_0_0j4
  · exact n8099_0_0j5
  · exact n8099_0_0j6
  · exact n8099_0_0j7
  · exact n8099_0_0j8
  · exact n8099_0_0j9
  · exact n8099_0_0j10
private theorem n8100_0_0j0 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t0
private theorem n8100_0_0j1 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t1
private theorem n8100_0_0j2 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t2
private theorem n8100_0_0j3 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t3
private theorem n8100_0_0j5 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t5
private theorem n8100_0_0j6 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8100_0_0v (fun _ => activeSpan133) n8100_0_0t6
private theorem n8100_0_0j7 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t7
private theorem n8100_0_0j8 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t8
private theorem n8100_0_0j9 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8100_0_0v (by simp) n8100_0_0t9
private theorem n8100_0_0j4 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8100_valid endpointValue8101_valid endpointPass8100_4
private theorem n8100_0_0j10 : SpanFeatureComponent (atomOwner ⟨8100,by decide⟩) 133 (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) (⟨139693321,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8100_valid endpointValue8101_valid endpointPass8100_10
theorem atomReplay8100 : Numerics.SpanFeatureBounds (atomOwner ⟨8100,by decide⟩) (atomSpan ⟨8100,by decide⟩) (atomLeft ⟨8100,by decide⟩) (atomRight ⟨8100,by decide⟩) := by
  have hs : atomSpan ⟨8100,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8100,by decide⟩ = (⟨30173382919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8100,by decide⟩ = (⟨139693321,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8100_0_0j0
  · exact n8100_0_0j1
  · exact n8100_0_0j2
  · exact n8100_0_0j3
  · exact n8100_0_0j4
  · exact n8100_0_0j5
  · exact n8100_0_0j6
  · exact n8100_0_0j7
  · exact n8100_0_0j8
  · exact n8100_0_0j9
  · exact n8100_0_0j10
private theorem n8101_0_0j0 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t0
private theorem n8101_0_0j1 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t1
private theorem n8101_0_0j2 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t2
private theorem n8101_0_0j3 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t3
private theorem n8101_0_0j5 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t5
private theorem n8101_0_0j6 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8101_0_0v (fun _ => activeSpan133) n8101_0_0t6
private theorem n8101_0_0j7 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t7
private theorem n8101_0_0j8 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t8
private theorem n8101_0_0j9 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8101_0_0v (by simp) n8101_0_0t9
private theorem n8101_0_0j4 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8101_valid endpointValue8102_valid endpointPass8101_4
private theorem n8101_0_0j10 : SpanFeatureComponent (atomOwner ⟨8101,by decide⟩) 133 (⟨139693321,209715200,by decide,by decide⟩ : ℚ) (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8101_valid endpointValue8102_valid endpointPass8101_10
theorem atomReplay8101 : Numerics.SpanFeatureBounds (atomOwner ⟨8101,by decide⟩) (atomSpan ⟨8101,by decide⟩) (atomLeft ⟨8101,by decide⟩) (atomRight ⟨8101,by decide⟩) := by
  have hs : atomSpan ⟨8101,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8101,by decide⟩ = (⟨139693321,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8101,by decide⟩ = (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8101_0_0j0
  · exact n8101_0_0j1
  · exact n8101_0_0j2
  · exact n8101_0_0j3
  · exact n8101_0_0j4
  · exact n8101_0_0j5
  · exact n8101_0_0j6
  · exact n8101_0_0j7
  · exact n8101_0_0j8
  · exact n8101_0_0j9
  · exact n8101_0_0j10
private theorem n8102_0_0j0 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t0
private theorem n8102_0_0j1 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t1
private theorem n8102_0_0j2 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t2
private theorem n8102_0_0j3 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t3
private theorem n8102_0_0j5 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t5
private theorem n8102_0_0j6 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8102_0_0v (fun _ => activeSpan133) n8102_0_0t6
private theorem n8102_0_0j7 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t7
private theorem n8102_0_0j8 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t8
private theorem n8102_0_0j9 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8102_0_0v (by simp) n8102_0_0t9
private theorem n8102_0_0j4 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8102_valid endpointValue8103_valid endpointPass8102_4
private theorem n8102_0_0j10 : SpanFeatureComponent (atomOwner ⟨8102,by decide⟩) 133 (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) (⟨471476701,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8102_valid endpointValue8103_valid endpointPass8102_10
theorem atomReplay8102 : Numerics.SpanFeatureBounds (atomOwner ⟨8102,by decide⟩) (atomSpan ⟨8102,by decide⟩) (atomLeft ⟨8102,by decide⟩) (atomRight ⟨8102,by decide⟩) := by
  have hs : atomSpan ⟨8102,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8102,by decide⟩ = (⟨30174132653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8102,by decide⟩ = (⟨471476701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8102_0_0j0
  · exact n8102_0_0j1
  · exact n8102_0_0j2
  · exact n8102_0_0j3
  · exact n8102_0_0j4
  · exact n8102_0_0j5
  · exact n8102_0_0j6
  · exact n8102_0_0j7
  · exact n8102_0_0j8
  · exact n8102_0_0j9
  · exact n8102_0_0j10
private theorem n8103_0_0j0 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t0
private theorem n8103_0_0j1 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t1
private theorem n8103_0_0j2 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t2
private theorem n8103_0_0j3 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t3
private theorem n8103_0_0j5 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t5
private theorem n8103_0_0j6 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8103_0_0v (fun _ => activeSpan133) n8103_0_0t6
private theorem n8103_0_0j7 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t7
private theorem n8103_0_0j8 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t8
private theorem n8103_0_0j9 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8103_0_0v (by simp) n8103_0_0t9
private theorem n8103_0_0j4 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8103_valid endpointValue8104_valid endpointPass8103_4
private theorem n8103_0_0j10 : SpanFeatureComponent (atomOwner ⟨8103,by decide⟩) 133 (⟨471476701,707788800,by decide,by decide⟩ : ℚ) (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8103_valid endpointValue8104_valid endpointPass8103_10
theorem atomReplay8103 : Numerics.SpanFeatureBounds (atomOwner ⟨8103,by decide⟩) (atomSpan ⟨8103,by decide⟩) (atomLeft ⟨8103,by decide⟩) (atomRight ⟨8103,by decide⟩) := by
  have hs : atomSpan ⟨8103,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8103,by decide⟩ = (⟨471476701,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8103,by decide⟩ = (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8103_0_0j0
  · exact n8103_0_0j1
  · exact n8103_0_0j2
  · exact n8103_0_0j3
  · exact n8103_0_0j4
  · exact n8103_0_0j5
  · exact n8103_0_0j6
  · exact n8103_0_0j7
  · exact n8103_0_0j8
  · exact n8103_0_0j9
  · exact n8103_0_0j10
private theorem n8104_0_0j0 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t0
private theorem n8104_0_0j1 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t1
private theorem n8104_0_0j2 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t2
private theorem n8104_0_0j3 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t3
private theorem n8104_0_0j5 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t5
private theorem n8104_0_0j6 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8104_0_0v (fun _ => activeSpan133) n8104_0_0t6
private theorem n8104_0_0j7 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t7
private theorem n8104_0_0j8 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t8
private theorem n8104_0_0j9 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8104_0_0v (by simp) n8104_0_0t9
private theorem n8104_0_0j4 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8104_valid endpointValue8105_valid endpointPass8104_4
private theorem n8104_0_0j10 : SpanFeatureComponent (atomOwner ⟨8104,by decide⟩) 133 (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8104_valid endpointValue8105_valid endpointPass8104_10
theorem atomReplay8104 : Numerics.SpanFeatureBounds (atomOwner ⟨8104,by decide⟩) (atomSpan ⟨8104,by decide⟩) (atomLeft ⟨8104,by decide⟩) (atomRight ⟨8104,by decide⟩) := by
  have hs : atomSpan ⟨8104,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8104,by decide⟩ = (⟨1117588369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8104,by decide⟩ = (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8104_0_0j0
  · exact n8104_0_0j1
  · exact n8104_0_0j2
  · exact n8104_0_0j3
  · exact n8104_0_0j4
  · exact n8104_0_0j5
  · exact n8104_0_0j6
  · exact n8104_0_0j7
  · exact n8104_0_0j8
  · exact n8104_0_0j9
  · exact n8104_0_0j10
private theorem n8105_0_0j0 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t0
private theorem n8105_0_0j1 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t1
private theorem n8105_0_0j2 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t2
private theorem n8105_0_0j3 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t3
private theorem n8105_0_0j5 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t5
private theorem n8105_0_0j6 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8105_0_0v (fun _ => activeSpan133) n8105_0_0t6
private theorem n8105_0_0j7 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t7
private theorem n8105_0_0j8 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t8
private theorem n8105_0_0j9 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8105_0_0v (by simp) n8105_0_0t9
private theorem n8105_0_0j4 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8105_valid endpointValue8106_valid endpointPass8105_4
private theorem n8105_0_0j10 : SpanFeatureComponent (atomOwner ⟨8105,by decide⟩) 133 (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8105_valid endpointValue8106_valid endpointPass8105_10
theorem atomReplay8105 : Numerics.SpanFeatureBounds (atomOwner ⟨8105,by decide⟩) (atomSpan ⟨8105,by decide⟩) (atomLeft ⟨8105,by decide⟩) (atomRight ⟨8105,by decide⟩) := by
  have hs : atomSpan ⟨8105,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8105,by decide⟩ = (⟨3771907993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8105,by decide⟩ = (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8105_0_0j0
  · exact n8105_0_0j1
  · exact n8105_0_0j2
  · exact n8105_0_0j3
  · exact n8105_0_0j4
  · exact n8105_0_0j5
  · exact n8105_0_0j6
  · exact n8105_0_0j7
  · exact n8105_0_0j8
  · exact n8105_0_0j9
  · exact n8105_0_0j10
private theorem n8106_0_0j0 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t0
private theorem n8106_0_0j1 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t1
private theorem n8106_0_0j2 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t2
private theorem n8106_0_0j3 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t3
private theorem n8106_0_0j5 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t5
private theorem n8106_0_0j6 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8106_0_0v (fun _ => activeSpan133) n8106_0_0t6
private theorem n8106_0_0j7 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t7
private theorem n8106_0_0j8 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t8
private theorem n8106_0_0j9 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8106_0_0v (by simp) n8106_0_0t9
private theorem n8106_0_0j4 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8106_valid endpointValue8107_valid endpointPass8106_4
private theorem n8106_0_0j10 : SpanFeatureComponent (atomOwner ⟨8106,by decide⟩) 133 (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) (⟨272859,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8106_valid endpointValue8107_valid endpointPass8106_10
theorem atomReplay8106 : Numerics.SpanFeatureBounds (atomOwner ⟨8106,by decide⟩) (atomSpan ⟨8106,by decide⟩) (atomLeft ⟨8106,by decide⟩) (atomRight ⟨8106,by decide⟩) := by
  have hs : atomSpan ⟨8106,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8106,by decide⟩ = (⟨30175642801,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8106,by decide⟩ = (⟨272859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8106_0_0j0
  · exact n8106_0_0j1
  · exact n8106_0_0j2
  · exact n8106_0_0j3
  · exact n8106_0_0j4
  · exact n8106_0_0j5
  · exact n8106_0_0j6
  · exact n8106_0_0j7
  · exact n8106_0_0j8
  · exact n8106_0_0j9
  · exact n8106_0_0j10
private theorem n8107_0_0j0 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t0
private theorem n8107_0_0j1 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t1
private theorem n8107_0_0j2 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t2
private theorem n8107_0_0j3 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t3
private theorem n8107_0_0j5 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t5
private theorem n8107_0_0j6 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8107_0_0v (fun _ => activeSpan133) n8107_0_0t6
private theorem n8107_0_0j7 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t7
private theorem n8107_0_0j8 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t8
private theorem n8107_0_0j9 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8107_0_0v (by simp) n8107_0_0t9
private theorem n8107_0_0j4 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8107_valid endpointValue8108_valid endpointPass8107_4
private theorem n8107_0_0j10 : SpanFeatureComponent (atomOwner ⟨8107,by decide⟩) 133 (⟨272859,409600,by decide,by decide⟩ : ℚ) (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8107_valid endpointValue8108_valid endpointPass8107_10
theorem atomReplay8107 : Numerics.SpanFeatureBounds (atomOwner ⟨8107,by decide⟩) (atomSpan ⟨8107,by decide⟩) (atomLeft ⟨8107,by decide⟩) (atomRight ⟨8107,by decide⟩) := by
  have hs : atomSpan ⟨8107,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8107,by decide⟩ = (⟨272859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8107,by decide⟩ = (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8107_0_0j0
  · exact n8107_0_0j1
  · exact n8107_0_0j2
  · exact n8107_0_0j3
  · exact n8107_0_0j4
  · exact n8107_0_0j5
  · exact n8107_0_0j6
  · exact n8107_0_0j7
  · exact n8107_0_0j8
  · exact n8107_0_0j9
  · exact n8107_0_0j10
private theorem n8108_0_0j0 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t0
private theorem n8108_0_0j1 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t1
private theorem n8108_0_0j2 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t2
private theorem n8108_0_0j3 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t3
private theorem n8108_0_0j5 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t5
private theorem n8108_0_0j6 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8108_0_0v (fun _ => activeSpan133) n8108_0_0t6
private theorem n8108_0_0j7 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t7
private theorem n8108_0_0j8 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t8
private theorem n8108_0_0j9 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8108_0_0v (by simp) n8108_0_0t9
private theorem n8108_0_0j4 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8108_valid endpointValue8109_valid endpointPass8108_4
private theorem n8108_0_0j10 : SpanFeatureComponent (atomOwner ⟨8108,by decide⟩) 133 (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8108_valid endpointValue8109_valid endpointPass8108_10
theorem atomReplay8108 : Numerics.SpanFeatureBounds (atomOwner ⟨8108,by decide⟩) (atomSpan ⟨8108,by decide⟩) (atomLeft ⟨8108,by decide⟩) (atomRight ⟨8108,by decide⟩) := by
  have hs : atomSpan ⟨8108,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8108,by decide⟩ = (⟨30176403119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8108,by decide⟩ = (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8108_0_0j0
  · exact n8108_0_0j1
  · exact n8108_0_0j2
  · exact n8108_0_0j3
  · exact n8108_0_0j4
  · exact n8108_0_0j5
  · exact n8108_0_0j6
  · exact n8108_0_0j7
  · exact n8108_0_0j8
  · exact n8108_0_0j9
  · exact n8108_0_0j10
private theorem n8109_0_0j0 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t0
private theorem n8109_0_0j1 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t1
private theorem n8109_0_0j2 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t2
private theorem n8109_0_0j3 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t3
private theorem n8109_0_0j5 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t5
private theorem n8109_0_0j6 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8109_0_0v (fun _ => activeSpan133) n8109_0_0t6
private theorem n8109_0_0j7 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t7
private theorem n8109_0_0j8 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t8
private theorem n8109_0_0j9 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8109_0_0v (by simp) n8109_0_0t9
private theorem n8109_0_0j4 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8109_valid endpointValue8110_valid endpointPass8109_4
private theorem n8109_0_0j10 : SpanFeatureComponent (atomOwner ⟨8109,by decide⟩) 133 (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8109_valid endpointValue8110_valid endpointPass8109_10
theorem atomReplay8109 : Numerics.SpanFeatureBounds (atomOwner ⟨8109,by decide⟩) (atomSpan ⟨8109,by decide⟩) (atomLeft ⟨8109,by decide⟩) (atomRight ⟨8109,by decide⟩) := by
  have hs : atomSpan ⟨8109,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8109,by decide⟩ = (⟨3772098071,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8109,by decide⟩ = (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8109_0_0j0
  · exact n8109_0_0j1
  · exact n8109_0_0j2
  · exact n8109_0_0j3
  · exact n8109_0_0j4
  · exact n8109_0_0j5
  · exact n8109_0_0j6
  · exact n8109_0_0j7
  · exact n8109_0_0j8
  · exact n8109_0_0j9
  · exact n8109_0_0j10
private theorem n8110_0_0j0 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t0
private theorem n8110_0_0j1 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t1
private theorem n8110_0_0j2 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t2
private theorem n8110_0_0j3 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t3
private theorem n8110_0_0j5 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t5
private theorem n8110_0_0j6 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8110_0_0v (fun _ => activeSpan133) n8110_0_0t6
private theorem n8110_0_0j7 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t7
private theorem n8110_0_0j8 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t8
private theorem n8110_0_0j9 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8110_0_0v (by simp) n8110_0_0t9
private theorem n8110_0_0j4 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8110_valid endpointValue8111_valid endpointPass8110_4
private theorem n8110_0_0j10 : SpanFeatureComponent (atomOwner ⟨8110,by decide⟩) 133 (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) (⟨471524219,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8110_valid endpointValue8111_valid endpointPass8110_10
theorem atomReplay8110 : Numerics.SpanFeatureBounds (atomOwner ⟨8110,by decide⟩) (atomSpan ⟨8110,by decide⟩) (atomLeft ⟨8110,by decide⟩) (atomRight ⟨8110,by decide⟩) := by
  have hs : atomSpan ⟨8110,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8110,by decide⟩ = (⟨1117672847,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8110,by decide⟩ = (⟨471524219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8110_0_0j0
  · exact n8110_0_0j1
  · exact n8110_0_0j2
  · exact n8110_0_0j3
  · exact n8110_0_0j4
  · exact n8110_0_0j5
  · exact n8110_0_0j6
  · exact n8110_0_0j7
  · exact n8110_0_0j8
  · exact n8110_0_0j9
  · exact n8110_0_0j10
private theorem n8111_0_0j0 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t0
private theorem n8111_0_0j1 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t1
private theorem n8111_0_0j2 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t2
private theorem n8111_0_0j3 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t3
private theorem n8111_0_0j5 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t5
private theorem n8111_0_0j6 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8111_0_0v (fun _ => activeSpan133) n8111_0_0t6
private theorem n8111_0_0j7 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t7
private theorem n8111_0_0j8 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t8
private theorem n8111_0_0j9 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8111_0_0v (by simp) n8111_0_0t9
private theorem n8111_0_0j4 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8111_valid endpointValue8112_valid endpointPass8111_4
private theorem n8111_0_0j10 : SpanFeatureComponent (atomOwner ⟨8111,by decide⟩) 133 (⟨471524219,707788800,by decide,by decide⟩ : ℚ) (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8111_valid endpointValue8112_valid endpointPass8111_10
theorem atomReplay8111 : Numerics.SpanFeatureBounds (atomOwner ⟨8111,by decide⟩) (atomSpan ⟨8111,by decide⟩) (atomLeft ⟨8111,by decide⟩) (atomRight ⟨8111,by decide⟩) := by
  have hs : atomSpan ⟨8111,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8111,by decide⟩ = (⟨471524219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8111,by decide⟩ = (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8111_0_0j0
  · exact n8111_0_0j1
  · exact n8111_0_0j2
  · exact n8111_0_0j3
  · exact n8111_0_0j4
  · exact n8111_0_0j5
  · exact n8111_0_0j6
  · exact n8111_0_0j7
  · exact n8111_0_0j8
  · exact n8111_0_0j9
  · exact n8111_0_0j10
private theorem n8112_0_0j0 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t0
private theorem n8112_0_0j1 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t1
private theorem n8112_0_0j2 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t2
private theorem n8112_0_0j3 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t3
private theorem n8112_0_0j5 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t5
private theorem n8112_0_0j6 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8112_0_0v (fun _ => activeSpan133) n8112_0_0t6
private theorem n8112_0_0j7 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t7
private theorem n8112_0_0j8 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t8
private theorem n8112_0_0j9 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8112_0_0v (by simp) n8112_0_0t9
private theorem n8112_0_0j4 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8112_valid endpointValue8113_valid endpointPass8112_4
private theorem n8112_0_0j10 : SpanFeatureComponent (atomOwner ⟨8112,by decide⟩) 133 (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) (⟨139714439,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8112_valid endpointValue8113_valid endpointPass8112_10
theorem atomReplay8112 : Numerics.SpanFeatureBounds (atomOwner ⟨8112,by decide⟩) (atomSpan ⟨8112,by decide⟩) (atomLeft ⟨8112,by decide⟩) (atomRight ⟨8112,by decide⟩) := by
  have hs : atomSpan ⟨8112,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8112,by decide⟩ = (⟨30177934003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8112,by decide⟩ = (⟨139714439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8112_0_0j0
  · exact n8112_0_0j1
  · exact n8112_0_0j2
  · exact n8112_0_0j3
  · exact n8112_0_0j4
  · exact n8112_0_0j5
  · exact n8112_0_0j6
  · exact n8112_0_0j7
  · exact n8112_0_0j8
  · exact n8112_0_0j9
  · exact n8112_0_0j10
private theorem n8113_0_0j0 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t0
private theorem n8113_0_0j1 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t1
private theorem n8113_0_0j2 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t2
private theorem n8113_0_0j3 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t3
private theorem n8113_0_0j5 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t5
private theorem n8113_0_0j6 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8113_0_0v (fun _ => activeSpan133) n8113_0_0t6
private theorem n8113_0_0j7 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t7
private theorem n8113_0_0j8 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t8
private theorem n8113_0_0j9 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8113_0_0v (by simp) n8113_0_0t9
private theorem n8113_0_0j4 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8113_valid endpointValue8114_valid endpointPass8113_4
private theorem n8113_0_0j10 : SpanFeatureComponent (atomOwner ⟨8113,by decide⟩) 133 (⟨139714439,209715200,by decide,by decide⟩ : ℚ) (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8113_valid endpointValue8114_valid endpointPass8113_10
theorem atomReplay8113 : Numerics.SpanFeatureBounds (atomOwner ⟨8113,by decide⟩) (atomSpan ⟨8113,by decide⟩) (atomLeft ⟨8113,by decide⟩) (atomRight ⟨8113,by decide⟩) := by
  have hs : atomSpan ⟨8113,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8113,by decide⟩ = (⟨139714439,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8113,by decide⟩ = (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8113_0_0j0
  · exact n8113_0_0j1
  · exact n8113_0_0j2
  · exact n8113_0_0j3
  · exact n8113_0_0j4
  · exact n8113_0_0j5
  · exact n8113_0_0j6
  · exact n8113_0_0j7
  · exact n8113_0_0j8
  · exact n8113_0_0j9
  · exact n8113_0_0j10
private theorem n8114_0_0j0 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t0
private theorem n8114_0_0j1 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t1
private theorem n8114_0_0j2 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t2
private theorem n8114_0_0j3 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t3
private theorem n8114_0_0j5 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t5
private theorem n8114_0_0j6 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8114_0_0v (fun _ => activeSpan133) n8114_0_0t6
private theorem n8114_0_0j7 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t7
private theorem n8114_0_0j8 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t8
private theorem n8114_0_0j9 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8114_0_0v (by simp) n8114_0_0t9
private theorem n8114_0_0j4 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8114_valid endpointValue8115_valid endpointPass8114_4
private theorem n8114_0_0j10 : SpanFeatureComponent (atomOwner ⟨8114,by decide⟩) 133 (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) (⟨58943537,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8114_valid endpointValue8115_valid endpointPass8114_10
theorem atomReplay8114 : Numerics.SpanFeatureBounds (atomOwner ⟨8114,by decide⟩) (atomSpan ⟨8114,by decide⟩) (atomLeft ⟨8114,by decide⟩) (atomRight ⟨8114,by decide⟩) := by
  have hs : atomSpan ⟨8114,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8114,by decide⟩ = (⟨30178704473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8114,by decide⟩ = (⟨58943537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8114_0_0j0
  · exact n8114_0_0j1
  · exact n8114_0_0j2
  · exact n8114_0_0j3
  · exact n8114_0_0j4
  · exact n8114_0_0j5
  · exact n8114_0_0j6
  · exact n8114_0_0j7
  · exact n8114_0_0j8
  · exact n8114_0_0j9
  · exact n8114_0_0j10
private theorem n8115_0_0j0 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t0
private theorem n8115_0_0j1 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t1
private theorem n8115_0_0j2 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t2
private theorem n8115_0_0j3 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t3
private theorem n8115_0_0j5 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t5
private theorem n8115_0_0j6 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8115_0_0v (fun _ => activeSpan133) n8115_0_0t6
private theorem n8115_0_0j7 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t7
private theorem n8115_0_0j8 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t8
private theorem n8115_0_0j9 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8115_0_0v (by simp) n8115_0_0t9
private theorem n8115_0_0j4 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8115_valid endpointValue8116_valid endpointPass8115_4
private theorem n8115_0_0j10 : SpanFeatureComponent (atomOwner ⟨8115,by decide⟩) 133 (⟨58943537,88473600,by decide,by decide⟩ : ℚ) (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8115_valid endpointValue8116_valid endpointPass8115_10
theorem atomReplay8115 : Numerics.SpanFeatureBounds (atomOwner ⟨8115,by decide⟩) (atomSpan ⟨8115,by decide⟩) (atomLeft ⟨8115,by decide⟩) (atomRight ⟨8115,by decide⟩) := by
  have hs : atomSpan ⟨8115,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8115,by decide⟩ = (⟨58943537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8115,by decide⟩ = (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8115_0_0j0
  · exact n8115_0_0j1
  · exact n8115_0_0j2
  · exact n8115_0_0j3
  · exact n8115_0_0j4
  · exact n8115_0_0j5
  · exact n8115_0_0j6
  · exact n8115_0_0j7
  · exact n8115_0_0j8
  · exact n8115_0_0j9
  · exact n8115_0_0j10
private theorem n8116_0_0j0 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t0
private theorem n8116_0_0j1 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t1
private theorem n8116_0_0j2 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t2
private theorem n8116_0_0j3 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t3
private theorem n8116_0_0j5 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t5
private theorem n8116_0_0j6 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8116_0_0v (fun _ => activeSpan133) n8116_0_0t6
private theorem n8116_0_0j7 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t7
private theorem n8116_0_0j8 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t8
private theorem n8116_0_0j9 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8116_0_0v (by simp) n8116_0_0t9
private theorem n8116_0_0j4 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8116_valid endpointValue8117_valid endpointPass8116_4
private theorem n8116_0_0j10 : SpanFeatureComponent (atomOwner ⟨8116,by decide⟩) 133 (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8116_valid endpointValue8117_valid endpointPass8116_10
theorem atomReplay8116 : Numerics.SpanFeatureBounds (atomOwner ⟨8116,by decide⟩) (atomSpan ⟨8116,by decide⟩) (atomLeft ⟨8116,by decide⟩) (atomRight ⟨8116,by decide⟩) := by
  have hs : atomSpan ⟨8116,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8116,by decide⟩ = (⟨1117758453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8116,by decide⟩ = (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8116_0_0j0
  · exact n8116_0_0j1
  · exact n8116_0_0j2
  · exact n8116_0_0j3
  · exact n8116_0_0j4
  · exact n8116_0_0j5
  · exact n8116_0_0j6
  · exact n8116_0_0j7
  · exact n8116_0_0j8
  · exact n8116_0_0j9
  · exact n8116_0_0j10
private theorem n8117_0_0j0 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t0
private theorem n8117_0_0j1 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t1
private theorem n8117_0_0j2 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t2
private theorem n8117_0_0j3 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t3
private theorem n8117_0_0j5 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t5
private theorem n8117_0_0j6 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8117_0_0v (fun _ => activeSpan133) n8117_0_0t6
private theorem n8117_0_0j7 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t7
private theorem n8117_0_0j8 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t8
private theorem n8117_0_0j9 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8117_0_0v (by simp) n8117_0_0t9
private theorem n8117_0_0j4 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8117_valid endpointValue8118_valid endpointPass8117_4
private theorem n8117_0_0j10 : SpanFeatureComponent (atomOwner ⟨8117,by decide⟩) 133 (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8117_valid endpointValue8118_valid endpointPass8117_10
theorem atomReplay8117 : Numerics.SpanFeatureBounds (atomOwner ⟨8117,by decide⟩) (atomSpan ⟨8117,by decide⟩) (atomLeft ⟨8117,by decide⟩) (atomRight ⟨8117,by decide⟩) := by
  have hs : atomSpan ⟨8117,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8117,by decide⟩ = (⟨3772483291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8117,by decide⟩ = (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8117_0_0j0
  · exact n8117_0_0j1
  · exact n8117_0_0j2
  · exact n8117_0_0j3
  · exact n8117_0_0j4
  · exact n8117_0_0j5
  · exact n8117_0_0j6
  · exact n8117_0_0j7
  · exact n8117_0_0j8
  · exact n8117_0_0j9
  · exact n8117_0_0j10
private theorem n8118_0_0j0 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t0
private theorem n8118_0_0j1 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t1
private theorem n8118_0_0j2 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t2
private theorem n8118_0_0j3 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t3
private theorem n8118_0_0j5 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t5
private theorem n8118_0_0j6 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8118_0_0v (fun _ => activeSpan133) n8118_0_0t6
private theorem n8118_0_0j7 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t7
private theorem n8118_0_0j8 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t8
private theorem n8118_0_0j9 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8118_0_0v (by simp) n8118_0_0t9
private theorem n8118_0_0j4 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8118_valid endpointValue8119_valid endpointPass8118_4
private theorem n8118_0_0j10 : SpanFeatureComponent (atomOwner ⟨8118,by decide⟩) 133 (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) (⟨17465651,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8118_valid endpointValue8119_valid endpointPass8118_10
theorem atomReplay8118 : Numerics.SpanFeatureBounds (atomOwner ⟨8118,by decide⟩) (atomSpan ⟨8118,by decide⟩) (atomLeft ⟨8118,by decide⟩) (atomRight ⟨8118,by decide⟩) := by
  have hs : atomSpan ⟨8118,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8118,by decide⟩ = (⟨30180255229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8118,by decide⟩ = (⟨17465651,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8118_0_0j0
  · exact n8118_0_0j1
  · exact n8118_0_0j2
  · exact n8118_0_0j3
  · exact n8118_0_0j4
  · exact n8118_0_0j5
  · exact n8118_0_0j6
  · exact n8118_0_0j7
  · exact n8118_0_0j8
  · exact n8118_0_0j9
  · exact n8118_0_0j10
private theorem n8119_0_0j0 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t0
private theorem n8119_0_0j1 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t1
private theorem n8119_0_0j2 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t2
private theorem n8119_0_0j3 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t3
private theorem n8119_0_0j5 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t5
private theorem n8119_0_0j6 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8119_0_0v (fun _ => activeSpan133) n8119_0_0t6
private theorem n8119_0_0j7 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t7
private theorem n8119_0_0j8 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t8
private theorem n8119_0_0j9 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8119_0_0v (by simp) n8119_0_0t9
private theorem n8119_0_0j4 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8119_valid endpointValue8120_valid endpointPass8119_4
private theorem n8119_0_0j10 : SpanFeatureComponent (atomOwner ⟨8119,by decide⟩) 133 (⟨17465651,26214400,by decide,by decide⟩ : ℚ) (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8119_valid endpointValue8120_valid endpointPass8119_10
theorem atomReplay8119 : Numerics.SpanFeatureBounds (atomOwner ⟨8119,by decide⟩) (atomSpan ⟨8119,by decide⟩) (atomLeft ⟨8119,by decide⟩) (atomRight ⟨8119,by decide⟩) := by
  have hs : atomSpan ⟨8119,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8119,by decide⟩ = (⟨17465651,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8119,by decide⟩ = (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8119_0_0j0
  · exact n8119_0_0j1
  · exact n8119_0_0j2
  · exact n8119_0_0j3
  · exact n8119_0_0j4
  · exact n8119_0_0j5
  · exact n8119_0_0j6
  · exact n8119_0_0j7
  · exact n8119_0_0j8
  · exact n8119_0_0j9
  · exact n8119_0_0j10
private theorem n8120_0_0j0 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t0
private theorem n8120_0_0j1 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t1
private theorem n8120_0_0j2 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t2
private theorem n8120_0_0j3 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t3
private theorem n8120_0_0j5 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t5
private theorem n8120_0_0j6 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8120_0_0v (fun _ => activeSpan133) n8120_0_0t6
private theorem n8120_0_0j7 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t7
private theorem n8120_0_0j8 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t8
private theorem n8120_0_0j9 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8120_0_0v (by simp) n8120_0_0t9
private theorem n8120_0_0j4 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8120_valid endpointValue8121_valid endpointPass8120_4
private theorem n8120_0_0j10 : SpanFeatureComponent (atomOwner ⟨8120,by decide⟩) 133 (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8120_valid endpointValue8121_valid endpointPass8120_10
theorem atomReplay8120 : Numerics.SpanFeatureBounds (atomOwner ⟨8120,by decide⟩) (atomSpan ⟨8120,by decide⟩) (atomLeft ⟨8120,by decide⟩) (atomRight ⟨8120,by decide⟩) := by
  have hs : atomSpan ⟨8120,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8120,by decide⟩ = (⟨30181035419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8120,by decide⟩ = (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8120_0_0j0
  · exact n8120_0_0j1
  · exact n8120_0_0j2
  · exact n8120_0_0j3
  · exact n8120_0_0j4
  · exact n8120_0_0j5
  · exact n8120_0_0j6
  · exact n8120_0_0j7
  · exact n8120_0_0j8
  · exact n8120_0_0j9
  · exact n8120_0_0j10
private theorem n8121_0_0j0 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t0
private theorem n8121_0_0j1 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t1
private theorem n8121_0_0j2 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t2
private theorem n8121_0_0j3 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t3
private theorem n8121_0_0j5 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t5
private theorem n8121_0_0j6 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8121_0_0v (fun _ => activeSpan133) n8121_0_0t6
private theorem n8121_0_0j7 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t7
private theorem n8121_0_0j8 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t8
private theorem n8121_0_0j9 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8121_0_0v (by simp) n8121_0_0t9
private theorem n8121_0_0j4 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8121_valid endpointValue8122_valid endpointPass8121_4
private theorem n8121_0_0j10 : SpanFeatureComponent (atomOwner ⟨8121,by decide⟩) 133 (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8121_valid endpointValue8122_valid endpointPass8121_10
theorem atomReplay8121 : Numerics.SpanFeatureBounds (atomOwner ⟨8121,by decide⟩) (atomSpan ⟨8121,by decide⟩) (atomLeft ⟨8121,by decide⟩) (atomRight ⟨8121,by decide⟩) := by
  have hs : atomSpan ⟨8121,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8121,by decide⟩ = (⟨3772678337,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8121,by decide⟩ = (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8121_0_0j0
  · exact n8121_0_0j1
  · exact n8121_0_0j2
  · exact n8121_0_0j3
  · exact n8121_0_0j4
  · exact n8121_0_0j5
  · exact n8121_0_0j6
  · exact n8121_0_0j7
  · exact n8121_0_0j8
  · exact n8121_0_0j9
  · exact n8121_0_0j10
private theorem n8122_0_0j0 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t0
private theorem n8122_0_0j1 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t1
private theorem n8122_0_0j2 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t2
private theorem n8122_0_0j3 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t3
private theorem n8122_0_0j5 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t5
private theorem n8122_0_0j6 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8122_0_0v (fun _ => activeSpan133) n8122_0_0t6
private theorem n8122_0_0j7 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t7
private theorem n8122_0_0j8 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t8
private theorem n8122_0_0j9 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8122_0_0v (by simp) n8122_0_0t9
private theorem n8122_0_0j4 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8122_valid endpointValue8123_valid endpointPass8122_4
private theorem n8122_0_0j10 : SpanFeatureComponent (atomOwner ⟨8122,by decide⟩) 133 (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) (⟨1799,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8122_valid endpointValue8123_valid endpointPass8122_10
theorem atomReplay8122 : Numerics.SpanFeatureBounds (atomOwner ⟨8122,by decide⟩) (atomSpan ⟨8122,by decide⟩) (atomLeft ⟨8122,by decide⟩) (atomRight ⟨8122,by decide⟩) := by
  have hs : atomSpan ⟨8122,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8122,by decide⟩ = (⟨1117845139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8122,by decide⟩ = (⟨1799,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8122_0_0j0
  · exact n8122_0_0j1
  · exact n8122_0_0j2
  · exact n8122_0_0j3
  · exact n8122_0_0j4
  · exact n8122_0_0j5
  · exact n8122_0_0j6
  · exact n8122_0_0j7
  · exact n8122_0_0j8
  · exact n8122_0_0j9
  · exact n8122_0_0j10
private theorem n8123_0_0j0 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t0
private theorem n8123_0_0j1 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t1
private theorem n8123_0_0j2 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t2
private theorem n8123_0_0j3 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t3
private theorem n8123_0_0j5 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t5
private theorem n8123_0_0j6 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8123_0_0v (fun _ => activeSpan133) n8123_0_0t6
private theorem n8123_0_0j7 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t7
private theorem n8123_0_0j8 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t8
private theorem n8123_0_0j9 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8123_0_0v (by simp) n8123_0_0t9
private theorem n8123_0_0j4 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8123_valid endpointValue8124_valid endpointPass8123_4
private theorem n8123_0_0j10 : SpanFeatureComponent (atomOwner ⟨8123,by decide⟩) 133 (⟨1799,2700,by decide,by decide⟩ : ℚ) (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8123_valid endpointValue8124_valid endpointPass8123_10
theorem atomReplay8123 : Numerics.SpanFeatureBounds (atomOwner ⟨8123,by decide⟩) (atomSpan ⟨8123,by decide⟩) (atomLeft ⟨8123,by decide⟩) (atomRight ⟨8123,by decide⟩) := by
  have hs : atomSpan ⟨8123,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8123,by decide⟩ = (⟨1799,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8123,by decide⟩ = (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8123_0_0j0
  · exact n8123_0_0j1
  · exact n8123_0_0j2
  · exact n8123_0_0j3
  · exact n8123_0_0j4
  · exact n8123_0_0j5
  · exact n8123_0_0j6
  · exact n8123_0_0j7
  · exact n8123_0_0j8
  · exact n8123_0_0j9
  · exact n8123_0_0j10
private theorem n8124_0_0j0 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t0
private theorem n8124_0_0j1 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t1
private theorem n8124_0_0j2 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t2
private theorem n8124_0_0j3 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t3
private theorem n8124_0_0j5 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t5
private theorem n8124_0_0j6 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8124_0_0v (fun _ => activeSpan133) n8124_0_0t6
private theorem n8124_0_0j7 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t7
private theorem n8124_0_0j8 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t8
private theorem n8124_0_0j9 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8124_0_0v (by simp) n8124_0_0t9
private theorem n8124_0_0j4 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8124_valid endpointValue8125_valid endpointPass8124_4
private theorem n8124_0_0j10 : SpanFeatureComponent (atomOwner ⟨8124,by decide⟩) 133 (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) (⟨139736109,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8124_valid endpointValue8125_valid endpointPass8124_10
theorem atomReplay8124 : Numerics.SpanFeatureBounds (atomOwner ⟨8124,by decide⟩) (atomSpan ⟨8124,by decide⟩) (atomLeft ⟨8124,by decide⟩) (atomRight ⟨8124,by decide⟩) := by
  have hs : atomSpan ⟨8124,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8124,by decide⟩ = (⟨30182605183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8124,by decide⟩ = (⟨139736109,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8124_0_0j0
  · exact n8124_0_0j1
  · exact n8124_0_0j2
  · exact n8124_0_0j3
  · exact n8124_0_0j4
  · exact n8124_0_0j5
  · exact n8124_0_0j6
  · exact n8124_0_0j7
  · exact n8124_0_0j8
  · exact n8124_0_0j9
  · exact n8124_0_0j10
private theorem n8125_0_0j0 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t0
private theorem n8125_0_0j1 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t1
private theorem n8125_0_0j2 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t2
private theorem n8125_0_0j3 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t3
private theorem n8125_0_0j5 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t5
private theorem n8125_0_0j6 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8125_0_0v (fun _ => activeSpan133) n8125_0_0t6
private theorem n8125_0_0j7 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t7
private theorem n8125_0_0j8 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t8
private theorem n8125_0_0j9 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8125_0_0v (by simp) n8125_0_0t9
private theorem n8125_0_0j4 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8125_valid endpointValue8126_valid endpointPass8125_4
private theorem n8125_0_0j10 : SpanFeatureComponent (atomOwner ⟨8125,by decide⟩) 133 (⟨139736109,209715200,by decide,by decide⟩ : ℚ) (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8125_valid endpointValue8126_valid endpointPass8125_10
theorem atomReplay8125 : Numerics.SpanFeatureBounds (atomOwner ⟨8125,by decide⟩) (atomSpan ⟨8125,by decide⟩) (atomLeft ⟨8125,by decide⟩) (atomRight ⟨8125,by decide⟩) := by
  have hs : atomSpan ⟨8125,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8125,by decide⟩ = (⟨139736109,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8125,by decide⟩ = (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8125_0_0j0
  · exact n8125_0_0j1
  · exact n8125_0_0j2
  · exact n8125_0_0j3
  · exact n8125_0_0j4
  · exact n8125_0_0j5
  · exact n8125_0_0j6
  · exact n8125_0_0j7
  · exact n8125_0_0j8
  · exact n8125_0_0j9
  · exact n8125_0_0j10
private theorem n8126_0_0j0 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t0
private theorem n8126_0_0j1 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t1
private theorem n8126_0_0j2 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t2
private theorem n8126_0_0j3 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t3
private theorem n8126_0_0j5 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t5
private theorem n8126_0_0j6 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8126_0_0v (fun _ => activeSpan133) n8126_0_0t6
private theorem n8126_0_0j7 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t7
private theorem n8126_0_0j8 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t8
private theorem n8126_0_0j9 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8126_0_0v (by simp) n8126_0_0t9
private theorem n8126_0_0j4 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8126_valid endpointValue8127_valid endpointPass8126_4
private theorem n8126_0_0j10 : SpanFeatureComponent (atomOwner ⟨8126,by decide⟩) 133 (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) (⟨471621727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8126_valid endpointValue8127_valid endpointPass8126_10
theorem atomReplay8126 : Numerics.SpanFeatureBounds (atomOwner ⟨8126,by decide⟩) (atomSpan ⟨8126,by decide⟩) (atomLeft ⟨8126,by decide⟩) (atomRight ⟨8126,by decide⟩) := by
  have hs : atomSpan ⟨8126,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8126,by decide⟩ = (⟨30183394661,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8126,by decide⟩ = (⟨471621727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8126_0_0j0
  · exact n8126_0_0j1
  · exact n8126_0_0j2
  · exact n8126_0_0j3
  · exact n8126_0_0j4
  · exact n8126_0_0j5
  · exact n8126_0_0j6
  · exact n8126_0_0j7
  · exact n8126_0_0j8
  · exact n8126_0_0j9
  · exact n8126_0_0j10
private theorem n8127_0_0j0 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t0
private theorem n8127_0_0j1 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t1
private theorem n8127_0_0j2 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t2
private theorem n8127_0_0j3 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t3
private theorem n8127_0_0j5 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t5
private theorem n8127_0_0j6 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8127_0_0v (fun _ => activeSpan133) n8127_0_0t6
private theorem n8127_0_0j7 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t7
private theorem n8127_0_0j8 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t8
private theorem n8127_0_0j9 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8127_0_0v (by simp) n8127_0_0t9
private theorem n8127_0_0j4 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8127_valid endpointValue8128_valid endpointPass8127_4
private theorem n8127_0_0j10 : SpanFeatureComponent (atomOwner ⟨8127,by decide⟩) 133 (⟨471621727,707788800,by decide,by decide⟩ : ℚ) (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8127_valid endpointValue8128_valid endpointPass8127_10
theorem atomReplay8127 : Numerics.SpanFeatureBounds (atomOwner ⟨8127,by decide⟩) (atomSpan ⟨8127,by decide⟩) (atomLeft ⟨8127,by decide⟩) (atomRight ⟨8127,by decide⟩) := by
  have hs : atomSpan ⟨8127,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8127,by decide⟩ = (⟨471621727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8127,by decide⟩ = (⟨1117932857,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8127_0_0j0
  · exact n8127_0_0j1
  · exact n8127_0_0j2
  · exact n8127_0_0j3
  · exact n8127_0_0j4
  · exact n8127_0_0j5
  · exact n8127_0_0j6
  · exact n8127_0_0j7
  · exact n8127_0_0j8
  · exact n8127_0_0j9
  · exact n8127_0_0j10

theorem replayPart253 : CoversIndices AtomReplayed 8096 8128 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8096 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8096
  · intro h
    exact atomReplay8097
  · intro h
    exact atomReplay8098
  · intro h
    exact atomReplay8099
  · intro h
    exact atomReplay8100
  · intro h
    exact atomReplay8101
  · intro h
    exact atomReplay8102
  · intro h
    exact atomReplay8103
  · intro h
    exact atomReplay8104
  · intro h
    exact atomReplay8105
  · intro h
    exact atomReplay8106
  · intro h
    exact atomReplay8107
  · intro h
    exact atomReplay8108
  · intro h
    exact atomReplay8109
  · intro h
    exact atomReplay8110
  · intro h
    exact atomReplay8111
  · intro h
    exact atomReplay8112
  · intro h
    exact atomReplay8113
  · intro h
    exact atomReplay8114
  · intro h
    exact atomReplay8115
  · intro h
    exact atomReplay8116
  · intro h
    exact atomReplay8117
  · intro h
    exact atomReplay8118
  · intro h
    exact atomReplay8119
  · intro h
    exact atomReplay8120
  · intro h
    exact atomReplay8121
  · intro h
    exact atomReplay8122
  · intro h
    exact atomReplay8123
  · intro h
    exact atomReplay8124
  · intro h
    exact atomReplay8125
  · intro h
    exact atomReplay8126
  · intro h
    exact atomReplay8127
end Frankl.CertificateFeature
