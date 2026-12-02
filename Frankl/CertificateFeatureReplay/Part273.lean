import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part273
import Frankl.CertificateFeatureReplay.Part271
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8736_0_0j0 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t0
private theorem n8736_0_0j1 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t1
private theorem n8736_0_0j2 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t2
private theorem n8736_0_0j3 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t3
private theorem n8736_0_0j5 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t5
private theorem n8736_0_0j6 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8736_0_0v (fun _ => activeSpan134) n8736_0_0t6
private theorem n8736_0_0j7 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t7
private theorem n8736_0_0j8 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t8
private theorem n8736_0_0j9 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8736_0_0v (by simp) n8736_0_0t9
private theorem n8736_0_0j4 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8736_valid endpointValue8737_valid endpointPass8736_4
private theorem n8736_0_0j10 : SpanFeatureComponent (atomOwner ⟨8736,by decide⟩) 134 (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) (⟨3518289,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8736_valid endpointValue8737_valid endpointPass8736_10
theorem atomReplay8736 : Numerics.SpanFeatureBounds (atomOwner ⟨8736,by decide⟩) (atomSpan ⟨8736,by decide⟩) (atomLeft ⟨8736,by decide⟩) (atomRight ⟨8736,by decide⟩) := by
  have hs : atomSpan ⟨8736,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8736,by decide⟩ = (⟨30397648069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8736,by decide⟩ = (⟨3518289,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8736_0_0j0
  · exact n8736_0_0j1
  · exact n8736_0_0j2
  · exact n8736_0_0j3
  · exact n8736_0_0j4
  · exact n8736_0_0j5
  · exact n8736_0_0j6
  · exact n8736_0_0j7
  · exact n8736_0_0j8
  · exact n8736_0_0j9
  · exact n8736_0_0j10
private theorem n8737_0_0j0 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t0
private theorem n8737_0_0j1 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t1
private theorem n8737_0_0j2 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t2
private theorem n8737_0_0j3 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t3
private theorem n8737_0_0j5 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t5
private theorem n8737_0_0j6 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8737_0_0v (fun _ => activeSpan134) n8737_0_0t6
private theorem n8737_0_0j7 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t7
private theorem n8737_0_0j8 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t8
private theorem n8737_0_0j9 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8737_0_0v (by simp) n8737_0_0t9
private theorem n8737_0_0j4 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8737_valid endpointValue8738_valid endpointPass8737_4
private theorem n8737_0_0j10 : SpanFeatureComponent (atomOwner ⟨8737,by decide⟩) 134 (⟨3518289,5242880,by decide,by decide⟩ : ℚ) (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8737_valid endpointValue8738_valid endpointPass8737_10
theorem atomReplay8737 : Numerics.SpanFeatureBounds (atomOwner ⟨8737,by decide⟩) (atomSpan ⟨8737,by decide⟩) (atomLeft ⟨8737,by decide⟩) (atomRight ⟨8737,by decide⟩) := by
  have hs : atomSpan ⟨8737,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8737,by decide⟩ = (⟨3518289,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8737,by decide⟩ = (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8737_0_0j0
  · exact n8737_0_0j1
  · exact n8737_0_0j2
  · exact n8737_0_0j3
  · exact n8737_0_0j4
  · exact n8737_0_0j5
  · exact n8737_0_0j6
  · exact n8737_0_0j7
  · exact n8737_0_0j8
  · exact n8737_0_0j9
  · exact n8737_0_0j10
private theorem n8738_0_0j0 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t0
private theorem n8738_0_0j1 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t1
private theorem n8738_0_0j2 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t2
private theorem n8738_0_0j3 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t3
private theorem n8738_0_0j5 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t5
private theorem n8738_0_0j6 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8738_0_0v (fun _ => activeSpan134) n8738_0_0t6
private theorem n8738_0_0j7 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t7
private theorem n8738_0_0j8 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t8
private theorem n8738_0_0j9 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8738_0_0v (by simp) n8738_0_0t9
private theorem n8738_0_0j4 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8738_valid endpointValue8739_valid endpointPass8738_4
private theorem n8738_0_0j10 : SpanFeatureComponent (atomOwner ⟨8738,by decide⟩) 134 (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8738_valid endpointValue8739_valid endpointPass8738_10
theorem atomReplay8738 : Numerics.SpanFeatureBounds (atomOwner ⟨8738,by decide⟩) (atomSpan ⟨8738,by decide⟩) (atomLeft ⟨8738,by decide⟩) (atomRight ⟨8738,by decide⟩) := by
  have hs : atomSpan ⟨8738,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8738,by decide⟩ = (⟨30398386787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8738,by decide⟩ = (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8738_0_0j0
  · exact n8738_0_0j1
  · exact n8738_0_0j2
  · exact n8738_0_0j3
  · exact n8738_0_0j4
  · exact n8738_0_0j5
  · exact n8738_0_0j6
  · exact n8738_0_0j7
  · exact n8738_0_0j8
  · exact n8738_0_0j9
  · exact n8738_0_0j10
private theorem n8739_0_0j0 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t0
private theorem n8739_0_0j1 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t1
private theorem n8739_0_0j2 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t2
private theorem n8739_0_0j3 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t3
private theorem n8739_0_0j5 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t5
private theorem n8739_0_0j6 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8739_0_0v (fun _ => activeSpan134) n8739_0_0t6
private theorem n8739_0_0j7 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t7
private theorem n8739_0_0j8 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t8
private theorem n8739_0_0j9 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8739_0_0v (by simp) n8739_0_0t9
private theorem n8739_0_0j4 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8739_valid endpointValue8740_valid endpointPass8739_4
private theorem n8739_0_0j10 : SpanFeatureComponent (atomOwner ⟨8739,by decide⟩) 134 (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) (⟨45035747,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8739_valid endpointValue8740_valid endpointPass8739_10
theorem atomReplay8739 : Numerics.SpanFeatureBounds (atomOwner ⟨8739,by decide⟩) (atomSpan ⟨8739,by decide⟩) (atomLeft ⟨8739,by decide⟩) (atomRight ⟨8739,by decide⟩) := by
  have hs : atomSpan ⟨8739,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8739,by decide⟩ = (⟨3799844693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8739,by decide⟩ = (⟨45035747,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8739_0_0j0
  · exact n8739_0_0j1
  · exact n8739_0_0j2
  · exact n8739_0_0j3
  · exact n8739_0_0j4
  · exact n8739_0_0j5
  · exact n8739_0_0j6
  · exact n8739_0_0j7
  · exact n8739_0_0j8
  · exact n8739_0_0j9
  · exact n8739_0_0j10
private theorem n8740_0_0j0 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t0
private theorem n8740_0_0j1 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t1
private theorem n8740_0_0j2 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t2
private theorem n8740_0_0j3 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t3
private theorem n8740_0_0j5 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t5
private theorem n8740_0_0j6 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8740_0_0v (fun _ => activeSpan134) n8740_0_0t6
private theorem n8740_0_0j7 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t7
private theorem n8740_0_0j8 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t8
private theorem n8740_0_0j9 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8740_0_0v (by simp) n8740_0_0t9
private theorem n8740_0_0j4 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8740_valid endpointValue8741_valid endpointPass8740_4
private theorem n8740_0_0j10 : SpanFeatureComponent (atomOwner ⟨8740,by decide⟩) 134 (⟨45035747,67108864,by decide,by decide⟩ : ℚ) (⟨59374027,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8740_valid endpointValue8741_valid endpointPass8740_10
theorem atomReplay8740 : Numerics.SpanFeatureBounds (atomOwner ⟨8740,by decide⟩) (atomSpan ⟨8740,by decide⟩) (atomLeft ⟨8740,by decide⟩) (atomRight ⟨8740,by decide⟩) := by
  have hs : atomSpan ⟨8740,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8740,by decide⟩ = (⟨45035747,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8740,by decide⟩ = (⟨59374027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8740_0_0j0
  · exact n8740_0_0j1
  · exact n8740_0_0j2
  · exact n8740_0_0j3
  · exact n8740_0_0j4
  · exact n8740_0_0j5
  · exact n8740_0_0j6
  · exact n8740_0_0j7
  · exact n8740_0_0j8
  · exact n8740_0_0j9
  · exact n8740_0_0j10
private theorem n8741_0_0j0 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t0
private theorem n8741_0_0j1 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t1
private theorem n8741_0_0j2 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t2
private theorem n8741_0_0j3 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t3
private theorem n8741_0_0j5 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t5
private theorem n8741_0_0j6 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8741_0_0v (fun _ => activeSpan134) n8741_0_0t6
private theorem n8741_0_0j7 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t7
private theorem n8741_0_0j8 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t8
private theorem n8741_0_0j9 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8741_0_0v (by simp) n8741_0_0t9
private theorem n8741_0_0j4 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8741_valid endpointValue8742_valid endpointPass8741_4
private theorem n8741_0_0j10 : SpanFeatureComponent (atomOwner ⟨8741,by decide⟩) 134 (⟨59374027,88473600,by decide,by decide⟩ : ℚ) (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8741_valid endpointValue8742_valid endpointPass8741_10
theorem atomReplay8741 : Numerics.SpanFeatureBounds (atomOwner ⟨8741,by decide⟩) (atomSpan ⟨8741,by decide⟩) (atomLeft ⟨8741,by decide⟩) (atomRight ⟨8741,by decide⟩) := by
  have hs : atomSpan ⟨8741,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8741,by decide⟩ = (⟨59374027,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8741,by decide⟩ = (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8741_0_0j0
  · exact n8741_0_0j1
  · exact n8741_0_0j2
  · exact n8741_0_0j3
  · exact n8741_0_0j4
  · exact n8741_0_0j5
  · exact n8741_0_0j6
  · exact n8741_0_0j7
  · exact n8741_0_0j8
  · exact n8741_0_0j9
  · exact n8741_0_0j10
private theorem n8742_0_0j0 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t0
private theorem n8742_0_0j1 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t1
private theorem n8742_0_0j2 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t2
private theorem n8742_0_0j3 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t3
private theorem n8742_0_0j5 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t5
private theorem n8742_0_0j6 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8742_0_0v (fun _ => activeSpan134) n8742_0_0t6
private theorem n8742_0_0j7 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t7
private theorem n8742_0_0j8 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t8
private theorem n8742_0_0j9 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8742_0_0v (by simp) n8742_0_0t9
private theorem n8742_0_0j4 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8742_valid endpointValue8743_valid endpointPass8742_4
private theorem n8742_0_0j10 : SpanFeatureComponent (atomOwner ⟨8742,by decide⟩) 134 (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) (⟨140741897,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8742_valid endpointValue8743_valid endpointPass8742_10
theorem atomReplay8742 : Numerics.SpanFeatureBounds (atomOwner ⟨8742,by decide⟩) (atomSpan ⟨8742,by decide⟩) (atomLeft ⟨8742,by decide⟩) (atomRight ⟨8742,by decide⟩) := by
  have hs : atomSpan ⟨8742,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8742,by decide⟩ = (⟨6079975067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8742,by decide⟩ = (⟨140741897,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8742_0_0j0
  · exact n8742_0_0j1
  · exact n8742_0_0j2
  · exact n8742_0_0j3
  · exact n8742_0_0j4
  · exact n8742_0_0j5
  · exact n8742_0_0j6
  · exact n8742_0_0j7
  · exact n8742_0_0j8
  · exact n8742_0_0j9
  · exact n8742_0_0j10
private theorem n8743_0_0j0 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t0
private theorem n8743_0_0j1 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t1
private theorem n8743_0_0j2 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t2
private theorem n8743_0_0j3 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t3
private theorem n8743_0_0j5 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t5
private theorem n8743_0_0j6 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8743_0_0v (fun _ => activeSpan134) n8743_0_0t6
private theorem n8743_0_0j7 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t7
private theorem n8743_0_0j8 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t8
private theorem n8743_0_0j9 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8743_0_0v (by simp) n8743_0_0t9
private theorem n8743_0_0j4 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8743_valid endpointValue8744_valid endpointPass8743_4
private theorem n8743_0_0j10 : SpanFeatureComponent (atomOwner ⟨8743,by decide⟩) 134 (⟨140741897,209715200,by decide,by decide⟩ : ℚ) (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8743_valid endpointValue8744_valid endpointPass8743_10
theorem atomReplay8743 : Numerics.SpanFeatureBounds (atomOwner ⟨8743,by decide⟩) (atomSpan ⟨8743,by decide⟩) (atomLeft ⟨8743,by decide⟩) (atomRight ⟨8743,by decide⟩) := by
  have hs : atomSpan ⟨8743,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8743,by decide⟩ = (⟨140741897,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8743,by decide⟩ = (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8743_0_0j0
  · exact n8743_0_0j1
  · exact n8743_0_0j2
  · exact n8743_0_0j3
  · exact n8743_0_0j4
  · exact n8743_0_0j5
  · exact n8743_0_0j6
  · exact n8743_0_0j7
  · exact n8743_0_0j8
  · exact n8743_0_0j9
  · exact n8743_0_0j10
private theorem n8744_0_0j0 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t0
private theorem n8744_0_0j1 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t1
private theorem n8744_0_0j2 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t2
private theorem n8744_0_0j3 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t3
private theorem n8744_0_0j5 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t5
private theorem n8744_0_0j6 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8744_0_0v (fun _ => activeSpan134) n8744_0_0t6
private theorem n8744_0_0j7 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t7
private theorem n8744_0_0j8 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t8
private theorem n8744_0_0j9 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8744_0_0v (by simp) n8744_0_0t9
private theorem n8744_0_0j4 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8744_valid endpointValue8745_valid endpointPass8744_4
private theorem n8744_0_0j10 : SpanFeatureComponent (atomOwner ⟨8744,by decide⟩) 134 (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) (⟨95003129,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8744_valid endpointValue8745_valid endpointPass8744_10
theorem atomReplay8744 : Numerics.SpanFeatureBounds (atomOwner ⟨8744,by decide⟩) (atomSpan ⟨8744,by decide⟩) (atomLeft ⟨8744,by decide⟩) (atomRight ⟨8744,by decide⟩) := by
  have hs : atomSpan ⟨8744,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8744,by decide⟩ = (⟨30400625069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8744,by decide⟩ = (⟨95003129,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8744_0_0j0
  · exact n8744_0_0j1
  · exact n8744_0_0j2
  · exact n8744_0_0j3
  · exact n8744_0_0j4
  · exact n8744_0_0j5
  · exact n8744_0_0j6
  · exact n8744_0_0j7
  · exact n8744_0_0j8
  · exact n8744_0_0j9
  · exact n8744_0_0j10
private theorem n8745_0_0j0 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t0
private theorem n8745_0_0j1 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t1
private theorem n8745_0_0j2 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t2
private theorem n8745_0_0j3 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t3
private theorem n8745_0_0j5 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t5
private theorem n8745_0_0j6 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8745_0_0v (fun _ => activeSpan134) n8745_0_0t6
private theorem n8745_0_0j7 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t7
private theorem n8745_0_0j8 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t8
private theorem n8745_0_0j9 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8745_0_0v (by simp) n8745_0_0t9
private theorem n8745_0_0j4 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8745_valid endpointValue8746_valid endpointPass8745_4
private theorem n8745_0_0j10 : SpanFeatureComponent (atomOwner ⟨8745,by decide⟩) 134 (⟨95003129,141557760,by decide,by decide⟩ : ℚ) (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8745_valid endpointValue8746_valid endpointPass8745_10
theorem atomReplay8745 : Numerics.SpanFeatureBounds (atomOwner ⟨8745,by decide⟩) (atomSpan ⟨8745,by decide⟩) (atomLeft ⟨8745,by decide⟩) (atomRight ⟨8745,by decide⟩) := by
  have hs : atomSpan ⟨8745,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8745,by decide⟩ = (⟨95003129,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8745,by decide⟩ = (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8745_0_0j0
  · exact n8745_0_0j1
  · exact n8745_0_0j2
  · exact n8745_0_0j3
  · exact n8745_0_0j4
  · exact n8745_0_0j5
  · exact n8745_0_0j6
  · exact n8745_0_0j7
  · exact n8745_0_0j8
  · exact n8745_0_0j9
  · exact n8745_0_0j10
private theorem n8746_0_0j0 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t0
private theorem n8746_0_0j1 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t1
private theorem n8746_0_0j2 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t2
private theorem n8746_0_0j3 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t3
private theorem n8746_0_0j5 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t5
private theorem n8746_0_0j6 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8746_0_0v (fun _ => activeSpan134) n8746_0_0t6
private theorem n8746_0_0j7 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t7
private theorem n8746_0_0j8 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t8
private theorem n8746_0_0j9 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8746_0_0v (by simp) n8746_0_0t9
private theorem n8746_0_0j4 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8746_valid endpointValue8747_valid endpointPass8746_4
private theorem n8746_0_0j10 : SpanFeatureComponent (atomOwner ⟨8746,by decide⟩) 134 (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8746_valid endpointValue8747_valid endpointPass8746_10
theorem atomReplay8746 : Numerics.SpanFeatureBounds (atomOwner ⟨8746,by decide⟩) (atomSpan ⟨8746,by decide⟩) (atomLeft ⟨8746,by decide⟩) (atomRight ⟨8746,by decide⟩) := by
  have hs : atomSpan ⟨8746,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8746,by decide⟩ = (⟨1125976977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8746,by decide⟩ = (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8746_0_0j0
  · exact n8746_0_0j1
  · exact n8746_0_0j2
  · exact n8746_0_0j3
  · exact n8746_0_0j4
  · exact n8746_0_0j5
  · exact n8746_0_0j6
  · exact n8746_0_0j7
  · exact n8746_0_0j8
  · exact n8746_0_0j9
  · exact n8746_0_0j10
private theorem n8747_0_0j0 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t0
private theorem n8747_0_0j1 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t1
private theorem n8747_0_0j2 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t2
private theorem n8747_0_0j3 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t3
private theorem n8747_0_0j5 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t5
private theorem n8747_0_0j6 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8747_0_0v (fun _ => activeSpan134) n8747_0_0t6
private theorem n8747_0_0j7 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t7
private theorem n8747_0_0j8 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t8
private theorem n8747_0_0j9 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8747_0_0v (by simp) n8747_0_0t9
private theorem n8747_0_0j4 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8747_valid endpointValue8748_valid endpointPass8747_4
private theorem n8747_0_0j10 : SpanFeatureComponent (atomOwner ⟨8747,by decide⟩) 134 (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8747_valid endpointValue8748_valid endpointPass8747_10
theorem atomReplay8747 : Numerics.SpanFeatureBounds (atomOwner ⟨8747,by decide⟩) (atomSpan ⟨8747,by decide⟩) (atomLeft ⟨8747,by decide⟩) (atomRight ⟨8747,by decide⟩) := by
  have hs : atomSpan ⟨8747,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8747,by decide⟩ = (⟨760043909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8747,by decide⟩ = (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8747_0_0j0
  · exact n8747_0_0j1
  · exact n8747_0_0j2
  · exact n8747_0_0j3
  · exact n8747_0_0j4
  · exact n8747_0_0j5
  · exact n8747_0_0j6
  · exact n8747_0_0j7
  · exact n8747_0_0j8
  · exact n8747_0_0j9
  · exact n8747_0_0j10
private theorem n8748_0_0j0 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t0
private theorem n8748_0_0j1 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t1
private theorem n8748_0_0j2 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t2
private theorem n8748_0_0j3 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t3
private theorem n8748_0_0j5 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t5
private theorem n8748_0_0j6 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8748_0_0v (fun _ => activeSpan134) n8748_0_0t6
private theorem n8748_0_0j7 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t7
private theorem n8748_0_0j8 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t8
private theorem n8748_0_0j9 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8748_0_0v (by simp) n8748_0_0t9
private theorem n8748_0_0j4 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8748_valid endpointValue8749_valid endpointPass8748_4
private theorem n8748_0_0j10 : SpanFeatureComponent (atomOwner ⟨8748,by decide⟩) 134 (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) (⟨274907,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8748_valid endpointValue8749_valid endpointPass8748_10
theorem atomReplay8748 : Numerics.SpanFeatureBounds (atomOwner ⟨8748,by decide⟩) (atomSpan ⟨8748,by decide⟩) (atomLeft ⟨8748,by decide⟩) (atomRight ⟨8748,by decide⟩) := by
  have hs : atomSpan ⟨8748,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8748,by decide⟩ = (⟨30402135217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8748,by decide⟩ = (⟨274907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8748_0_0j0
  · exact n8748_0_0j1
  · exact n8748_0_0j2
  · exact n8748_0_0j3
  · exact n8748_0_0j4
  · exact n8748_0_0j5
  · exact n8748_0_0j6
  · exact n8748_0_0j7
  · exact n8748_0_0j8
  · exact n8748_0_0j9
  · exact n8748_0_0j10
private theorem n8749_0_0j0 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t0
private theorem n8749_0_0j1 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t1
private theorem n8749_0_0j2 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t2
private theorem n8749_0_0j3 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t3
private theorem n8749_0_0j5 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t5
private theorem n8749_0_0j6 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8749_0_0v (fun _ => activeSpan134) n8749_0_0t6
private theorem n8749_0_0j7 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t7
private theorem n8749_0_0j8 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t8
private theorem n8749_0_0j9 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8749_0_0v (by simp) n8749_0_0t9
private theorem n8749_0_0j4 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8749_valid endpointValue8750_valid endpointPass8749_4
private theorem n8749_0_0j10 : SpanFeatureComponent (atomOwner ⟨8749,by decide⟩) 134 (⟨274907,409600,by decide,by decide⟩ : ℚ) (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8749_valid endpointValue8750_valid endpointPass8749_10
theorem atomReplay8749 : Numerics.SpanFeatureBounds (atomOwner ⟨8749,by decide⟩) (atomSpan ⟨8749,by decide⟩) (atomLeft ⟨8749,by decide⟩) (atomRight ⟨8749,by decide⟩) := by
  have hs : atomSpan ⟨8749,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8749,by decide⟩ = (⟨274907,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8749,by decide⟩ = (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8749_0_0j0
  · exact n8749_0_0j1
  · exact n8749_0_0j2
  · exact n8749_0_0j3
  · exact n8749_0_0j4
  · exact n8749_0_0j5
  · exact n8749_0_0j6
  · exact n8749_0_0j7
  · exact n8749_0_0j8
  · exact n8749_0_0j9
  · exact n8749_0_0j10
private theorem n8750_0_0j0 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t0
private theorem n8750_0_0j1 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t1
private theorem n8750_0_0j2 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t2
private theorem n8750_0_0j3 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t3
private theorem n8750_0_0j5 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t5
private theorem n8750_0_0j6 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8750_0_0v (fun _ => activeSpan134) n8750_0_0t6
private theorem n8750_0_0j7 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t7
private theorem n8750_0_0j8 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t8
private theorem n8750_0_0j9 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8750_0_0v (by simp) n8750_0_0t9
private theorem n8750_0_0j4 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8750_valid endpointValue8751_valid endpointPass8750_4
private theorem n8750_0_0j10 : SpanFeatureComponent (atomOwner ⟨8750,by decide⟩) 134 (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8750_valid endpointValue8751_valid endpointPass8750_10
theorem atomReplay8750 : Numerics.SpanFeatureBounds (atomOwner ⟨8750,by decide⟩) (atomSpan ⟨8750,by decide⟩) (atomLeft ⟨8750,by decide⟩) (atomRight ⟨8750,by decide⟩) := by
  have hs : atomSpan ⟨8750,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8750,by decide⟩ = (⟨6080579107,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8750,by decide⟩ = (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8750_0_0j0
  · exact n8750_0_0j1
  · exact n8750_0_0j2
  · exact n8750_0_0j3
  · exact n8750_0_0j4
  · exact n8750_0_0j5
  · exact n8750_0_0j6
  · exact n8750_0_0j7
  · exact n8750_0_0j8
  · exact n8750_0_0j9
  · exact n8750_0_0j10
private theorem n8751_0_0j0 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t0
private theorem n8751_0_0j1 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t1
private theorem n8751_0_0j2 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t2
private theorem n8751_0_0j3 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t3
private theorem n8751_0_0j5 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t5
private theorem n8751_0_0j6 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8751_0_0v (fun _ => activeSpan134) n8751_0_0t6
private theorem n8751_0_0j7 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t7
private theorem n8751_0_0j8 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t8
private theorem n8751_0_0j9 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8751_0_0v (by simp) n8751_0_0t9
private theorem n8751_0_0j4 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8751_valid endpointValue8752_valid endpointPass8751_4
private theorem n8751_0_0j10 : SpanFeatureComponent (atomOwner ⟨8751,by decide⟩) 134 (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) (⟨225212291,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8751_valid endpointValue8752_valid endpointPass8751_10
theorem atomReplay8751 : Numerics.SpanFeatureBounds (atomOwner ⟨8751,by decide⟩) (atomSpan ⟨8751,by decide⟩) (atomLeft ⟨8751,by decide⟩) (atomRight ⟨8751,by decide⟩) := by
  have hs : atomSpan ⟨8751,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8751,by decide⟩ = (⟨3800409623,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8751,by decide⟩ = (⟨225212291,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8751_0_0j0
  · exact n8751_0_0j1
  · exact n8751_0_0j2
  · exact n8751_0_0j3
  · exact n8751_0_0j4
  · exact n8751_0_0j5
  · exact n8751_0_0j6
  · exact n8751_0_0j7
  · exact n8751_0_0j8
  · exact n8751_0_0j9
  · exact n8751_0_0j10
private theorem n8752_0_0j0 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t0
private theorem n8752_0_0j1 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t1
private theorem n8752_0_0j2 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t2
private theorem n8752_0_0j3 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t3
private theorem n8752_0_0j5 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t5
private theorem n8752_0_0j6 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8752_0_0v (fun _ => activeSpan134) n8752_0_0t6
private theorem n8752_0_0j7 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t7
private theorem n8752_0_0j8 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t8
private theorem n8752_0_0j9 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8752_0_0v (by simp) n8752_0_0t9
private theorem n8752_0_0j4 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8752_valid endpointValue8753_valid endpointPass8752_4
private theorem n8752_0_0j10 : SpanFeatureComponent (atomOwner ⟨8752,by decide⟩) 134 (⟨225212291,335544320,by decide,by decide⟩ : ℚ) (⟨475063163,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8752_valid endpointValue8753_valid endpointPass8752_10
theorem atomReplay8752 : Numerics.SpanFeatureBounds (atomOwner ⟨8752,by decide⟩) (atomSpan ⟨8752,by decide⟩) (atomLeft ⟨8752,by decide⟩) (atomRight ⟨8752,by decide⟩) := by
  have hs : atomSpan ⟨8752,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8752,by decide⟩ = (⟨225212291,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8752,by decide⟩ = (⟨475063163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8752_0_0j0
  · exact n8752_0_0j1
  · exact n8752_0_0j2
  · exact n8752_0_0j3
  · exact n8752_0_0j4
  · exact n8752_0_0j5
  · exact n8752_0_0j6
  · exact n8752_0_0j7
  · exact n8752_0_0j8
  · exact n8752_0_0j9
  · exact n8752_0_0j10
private theorem n8753_0_0j0 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t0
private theorem n8753_0_0j1 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t1
private theorem n8753_0_0j2 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t2
private theorem n8753_0_0j3 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t3
private theorem n8753_0_0j5 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t5
private theorem n8753_0_0j6 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8753_0_0v (fun _ => activeSpan134) n8753_0_0t6
private theorem n8753_0_0j7 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t7
private theorem n8753_0_0j8 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t8
private theorem n8753_0_0j9 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8753_0_0v (by simp) n8753_0_0t9
private theorem n8753_0_0j4 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8753_valid endpointValue8754_valid endpointPass8753_4
private theorem n8753_0_0j10 : SpanFeatureComponent (atomOwner ⟨8753,by decide⟩) 134 (⟨475063163,707788800,by decide,by decide⟩ : ℚ) (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8753_valid endpointValue8754_valid endpointPass8753_10
theorem atomReplay8753 : Numerics.SpanFeatureBounds (atomOwner ⟨8753,by decide⟩) (atomSpan ⟨8753,by decide⟩) (atomLeft ⟨8753,by decide⟩) (atomRight ⟨8753,by decide⟩) := by
  have hs : atomSpan ⟨8753,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8753,by decide⟩ = (⟨475063163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8753,by decide⟩ = (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8753_0_0j0
  · exact n8753_0_0j1
  · exact n8753_0_0j2
  · exact n8753_0_0j3
  · exact n8753_0_0j4
  · exact n8753_0_0j5
  · exact n8753_0_0j6
  · exact n8753_0_0j7
  · exact n8753_0_0j8
  · exact n8753_0_0j9
  · exact n8753_0_0j10
private theorem n8754_0_0j0 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t0
private theorem n8754_0_0j1 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t1
private theorem n8754_0_0j2 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t2
private theorem n8754_0_0j3 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t3
private theorem n8754_0_0j5 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t5
private theorem n8754_0_0j6 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8754_0_0v (fun _ => activeSpan134) n8754_0_0t6
private theorem n8754_0_0j7 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t7
private theorem n8754_0_0j8 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t8
private theorem n8754_0_0j9 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8754_0_0v (by simp) n8754_0_0t9
private theorem n8754_0_0j4 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8754_valid endpointValue8755_valid endpointPass8754_4
private theorem n8754_0_0j10 : SpanFeatureComponent (atomOwner ⟨8754,by decide⟩) 134 (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) (⟨28152603,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8754_valid endpointValue8755_valid endpointPass8754_10
theorem atomReplay8754 : Numerics.SpanFeatureBounds (atomOwner ⟨8754,by decide⟩) (atomSpan ⟨8754,by decide⟩) (atomLeft ⟨8754,by decide⟩) (atomRight ⟨8754,by decide⟩) := by
  have hs : atomSpan ⟨8754,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8754,by decide⟩ = (⟨30404426419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8754,by decide⟩ = (⟨28152603,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8754_0_0j0
  · exact n8754_0_0j1
  · exact n8754_0_0j2
  · exact n8754_0_0j3
  · exact n8754_0_0j4
  · exact n8754_0_0j5
  · exact n8754_0_0j6
  · exact n8754_0_0j7
  · exact n8754_0_0j8
  · exact n8754_0_0j9
  · exact n8754_0_0j10
private theorem n8755_0_0j0 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t0
private theorem n8755_0_0j1 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t1
private theorem n8755_0_0j2 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t2
private theorem n8755_0_0j3 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t3
private theorem n8755_0_0j5 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t5
private theorem n8755_0_0j6 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8755_0_0v (fun _ => activeSpan134) n8755_0_0t6
private theorem n8755_0_0j7 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t7
private theorem n8755_0_0j8 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t8
private theorem n8755_0_0j9 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8755_0_0v (by simp) n8755_0_0t9
private theorem n8755_0_0j4 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8755_valid endpointValue8756_valid endpointPass8755_4
private theorem n8755_0_0j10 : SpanFeatureComponent (atomOwner ⟨8755,by decide⟩) 134 (⟨28152603,41943040,by decide,by decide⟩ : ℚ) (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8755_valid endpointValue8756_valid endpointPass8755_10
theorem atomReplay8755 : Numerics.SpanFeatureBounds (atomOwner ⟨8755,by decide⟩) (atomSpan ⟨8755,by decide⟩) (atomLeft ⟨8755,by decide⟩) (atomRight ⟨8755,by decide⟩) := by
  have hs : atomSpan ⟨8755,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8755,by decide⟩ = (⟨28152603,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8755,by decide⟩ = (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8755_0_0j0
  · exact n8755_0_0j1
  · exact n8755_0_0j2
  · exact n8755_0_0j3
  · exact n8755_0_0j4
  · exact n8755_0_0j5
  · exact n8755_0_0j6
  · exact n8755_0_0j7
  · exact n8755_0_0j8
  · exact n8755_0_0j9
  · exact n8755_0_0j10
private theorem n8756_0_0j0 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t0
private theorem n8756_0_0j1 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t1
private theorem n8756_0_0j2 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t2
private theorem n8756_0_0j3 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t3
private theorem n8756_0_0j5 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t5
private theorem n8756_0_0j6 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8756_0_0v (fun _ => activeSpan134) n8756_0_0t6
private theorem n8756_0_0j7 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t7
private theorem n8756_0_0j8 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t8
private theorem n8756_0_0j9 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8756_0_0v (by simp) n8756_0_0t9
private theorem n8756_0_0j4 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8756_valid endpointValue8757_valid endpointPass8756_4
private theorem n8756_0_0j10 : SpanFeatureComponent (atomOwner ⟨8756,by decide⟩) 134 (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) (⟨11877181,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8756_valid endpointValue8757_valid endpointPass8756_10
theorem atomReplay8756 : Numerics.SpanFeatureBounds (atomOwner ⟨8756,by decide⟩) (atomSpan ⟨8756,by decide⟩) (atomLeft ⟨8756,by decide⟩) (atomRight ⟨8756,by decide⟩) := by
  have hs : atomSpan ⟨8756,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8756,by decide⟩ = (⟨30405196889,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8756,by decide⟩ = (⟨11877181,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8756_0_0j0
  · exact n8756_0_0j1
  · exact n8756_0_0j2
  · exact n8756_0_0j3
  · exact n8756_0_0j4
  · exact n8756_0_0j5
  · exact n8756_0_0j6
  · exact n8756_0_0j7
  · exact n8756_0_0j8
  · exact n8756_0_0j9
  · exact n8756_0_0j10
private theorem n8757_0_0j0 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t0
private theorem n8757_0_0j1 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t1
private theorem n8757_0_0j2 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t2
private theorem n8757_0_0j3 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t3
private theorem n8757_0_0j5 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t5
private theorem n8757_0_0j6 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8757_0_0v (fun _ => activeSpan134) n8757_0_0t6
private theorem n8757_0_0j7 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t7
private theorem n8757_0_0j8 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t8
private theorem n8757_0_0j9 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8757_0_0v (by simp) n8757_0_0t9
private theorem n8757_0_0j4 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8757_valid endpointValue8758_valid endpointPass8757_4
private theorem n8757_0_0j10 : SpanFeatureComponent (atomOwner ⟨8757,by decide⟩) 134 (⟨11877181,17694720,by decide,by decide⟩ : ℚ) (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8757_valid endpointValue8758_valid endpointPass8757_10
theorem atomReplay8757 : Numerics.SpanFeatureBounds (atomOwner ⟨8757,by decide⟩) (atomSpan ⟨8757,by decide⟩) (atomLeft ⟨8757,by decide⟩) (atomRight ⟨8757,by decide⟩) := by
  have hs : atomSpan ⟨8757,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8757,by decide⟩ = (⟨11877181,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8757,by decide⟩ = (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8757_0_0j0
  · exact n8757_0_0j1
  · exact n8757_0_0j2
  · exact n8757_0_0j3
  · exact n8757_0_0j4
  · exact n8757_0_0j5
  · exact n8757_0_0j6
  · exact n8757_0_0j7
  · exact n8757_0_0j8
  · exact n8757_0_0j9
  · exact n8757_0_0j10
private theorem n8758_0_0j0 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t0
private theorem n8758_0_0j1 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t1
private theorem n8758_0_0j2 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t2
private theorem n8758_0_0j3 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t3
private theorem n8758_0_0j5 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t5
private theorem n8758_0_0j6 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8758_0_0v (fun _ => activeSpan134) n8758_0_0t6
private theorem n8758_0_0j7 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t7
private theorem n8758_0_0j8 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t8
private theorem n8758_0_0j9 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8758_0_0v (by simp) n8758_0_0t9
private theorem n8758_0_0j4 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8758_valid endpointValue8759_valid endpointPass8758_4
private theorem n8758_0_0j10 : SpanFeatureComponent (atomOwner ⟨8758,by decide⟩) 134 (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8758_valid endpointValue8759_valid endpointPass8758_10
theorem atomReplay8758 : Numerics.SpanFeatureBounds (atomOwner ⟨8758,by decide⟩) (atomSpan ⟨8758,by decide⟩) (atomLeft ⟨8758,by decide⟩) (atomRight ⟨8758,by decide⟩) := by
  have hs : atomSpan ⟨8758,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8758,by decide⟩ = (⟨1126147061,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8758,by decide⟩ = (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8758_0_0j0
  · exact n8758_0_0j1
  · exact n8758_0_0j2
  · exact n8758_0_0j3
  · exact n8758_0_0j4
  · exact n8758_0_0j5
  · exact n8758_0_0j6
  · exact n8758_0_0j7
  · exact n8758_0_0j8
  · exact n8758_0_0j9
  · exact n8758_0_0j10
private theorem n8759_0_0j0 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t0
private theorem n8759_0_0j1 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t1
private theorem n8759_0_0j2 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t2
private theorem n8759_0_0j3 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t3
private theorem n8759_0_0j5 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t5
private theorem n8759_0_0j6 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8759_0_0v (fun _ => activeSpan134) n8759_0_0t6
private theorem n8759_0_0j7 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t7
private theorem n8759_0_0j8 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t8
private theorem n8759_0_0j9 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8759_0_0v (by simp) n8759_0_0t9
private theorem n8759_0_0j4 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8759_valid endpointValue8760_valid endpointPass8759_4
private theorem n8759_0_0j10 : SpanFeatureComponent (atomOwner ⟨8759,by decide⟩) 134 (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8759_valid endpointValue8760_valid endpointPass8759_10
theorem atomReplay8759 : Numerics.SpanFeatureBounds (atomOwner ⟨8759,by decide⟩) (atomSpan ⟨8759,by decide⟩) (atomLeft ⟨8759,by decide⟩) (atomRight ⟨8759,by decide⟩) := by
  have hs : atomSpan ⟨8759,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8759,by decide⟩ = (⟨3800794843,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8759,by decide⟩ = (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8759_0_0j0
  · exact n8759_0_0j1
  · exact n8759_0_0j2
  · exact n8759_0_0j3
  · exact n8759_0_0j4
  · exact n8759_0_0j5
  · exact n8759_0_0j6
  · exact n8759_0_0j7
  · exact n8759_0_0j8
  · exact n8759_0_0j9
  · exact n8759_0_0j10
private theorem n8760_0_0j0 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t0
private theorem n8760_0_0j1 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t1
private theorem n8760_0_0j2 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t2
private theorem n8760_0_0j3 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t3
private theorem n8760_0_0j5 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t5
private theorem n8760_0_0j6 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8760_0_0v (fun _ => activeSpan134) n8760_0_0t6
private theorem n8760_0_0j7 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t7
private theorem n8760_0_0j8 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t8
private theorem n8760_0_0j9 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8760_0_0v (by simp) n8760_0_0t9
private theorem n8760_0_0j4 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8760_valid endpointValue8761_valid endpointPass8760_4
private theorem n8760_0_0j10 : SpanFeatureComponent (atomOwner ⟨8760,by decide⟩) 134 (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) (⟨17596723,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8760_valid endpointValue8761_valid endpointPass8760_10
theorem atomReplay8760 : Numerics.SpanFeatureBounds (atomOwner ⟨8760,by decide⟩) (atomSpan ⟨8760,by decide⟩) (atomLeft ⟨8760,by decide⟩) (atomRight ⟨8760,by decide⟩) := by
  have hs : atomSpan ⟨8760,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8760,by decide⟩ = (⟨6081349529,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8760,by decide⟩ = (⟨17596723,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8760_0_0j0
  · exact n8760_0_0j1
  · exact n8760_0_0j2
  · exact n8760_0_0j3
  · exact n8760_0_0j4
  · exact n8760_0_0j5
  · exact n8760_0_0j6
  · exact n8760_0_0j7
  · exact n8760_0_0j8
  · exact n8760_0_0j9
  · exact n8760_0_0j10
private theorem n8761_0_0j0 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t0
private theorem n8761_0_0j1 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t1
private theorem n8761_0_0j2 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t2
private theorem n8761_0_0j3 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t3
private theorem n8761_0_0j5 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t5
private theorem n8761_0_0j6 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8761_0_0v (fun _ => activeSpan134) n8761_0_0t6
private theorem n8761_0_0j7 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t7
private theorem n8761_0_0j8 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t8
private theorem n8761_0_0j9 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8761_0_0v (by simp) n8761_0_0t9
private theorem n8761_0_0j4 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8761_valid endpointValue8762_valid endpointPass8761_4
private theorem n8761_0_0j10 : SpanFeatureComponent (atomOwner ⟨8761,by decide⟩) 134 (⟨17596723,26214400,by decide,by decide⟩ : ℚ) (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8761_valid endpointValue8762_valid endpointPass8761_10
theorem atomReplay8761 : Numerics.SpanFeatureBounds (atomOwner ⟨8761,by decide⟩) (atomSpan ⟨8761,by decide⟩) (atomLeft ⟨8761,by decide⟩) (atomRight ⟨8761,by decide⟩) := by
  have hs : atomSpan ⟨8761,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8761,by decide⟩ = (⟨17596723,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8761,by decide⟩ = (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8761_0_0j0
  · exact n8761_0_0j1
  · exact n8761_0_0j2
  · exact n8761_0_0j3
  · exact n8761_0_0j4
  · exact n8761_0_0j5
  · exact n8761_0_0j6
  · exact n8761_0_0j7
  · exact n8761_0_0j8
  · exact n8761_0_0j9
  · exact n8761_0_0j10
private theorem n8762_0_0j0 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t0
private theorem n8762_0_0j1 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t1
private theorem n8762_0_0j2 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t2
private theorem n8762_0_0j3 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t3
private theorem n8762_0_0j5 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t5
private theorem n8762_0_0j6 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8762_0_0v (fun _ => activeSpan134) n8762_0_0t6
private theorem n8762_0_0j7 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t7
private theorem n8762_0_0j8 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t8
private theorem n8762_0_0j9 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8762_0_0v (by simp) n8762_0_0t9
private theorem n8762_0_0j4 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8762_valid endpointValue8763_valid endpointPass8762_4
private theorem n8762_0_0j10 : SpanFeatureComponent (atomOwner ⟨8762,by decide⟩) 134 (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8762_valid endpointValue8763_valid endpointPass8762_10
theorem atomReplay8762 : Numerics.SpanFeatureBounds (atomOwner ⟨8762,by decide⟩) (atomSpan ⟨8762,by decide⟩) (atomLeft ⟨8762,by decide⟩) (atomRight ⟨8762,by decide⟩) := by
  have hs : atomSpan ⟨8762,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8762,by decide⟩ = (⟨6081505567,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8762,by decide⟩ = (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8762_0_0j0
  · exact n8762_0_0j1
  · exact n8762_0_0j2
  · exact n8762_0_0j3
  · exact n8762_0_0j4
  · exact n8762_0_0j5
  · exact n8762_0_0j6
  · exact n8762_0_0j7
  · exact n8762_0_0j8
  · exact n8762_0_0j9
  · exact n8762_0_0j10
private theorem n8763_0_0j0 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t0
private theorem n8763_0_0j1 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t1
private theorem n8763_0_0j2 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t2
private theorem n8763_0_0j3 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t3
private theorem n8763_0_0j5 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t5
private theorem n8763_0_0j6 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8763_0_0v (fun _ => activeSpan134) n8763_0_0t6
private theorem n8763_0_0j7 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t7
private theorem n8763_0_0j8 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t8
private theorem n8763_0_0j9 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8763_0_0v (by simp) n8763_0_0t9
private theorem n8763_0_0j4 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8763_valid endpointValue8764_valid endpointPass8763_4
private theorem n8763_0_0j10 : SpanFeatureComponent (atomOwner ⟨8763,by decide⟩) 134 (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8763_valid endpointValue8764_valid endpointPass8763_10
theorem atomReplay8763 : Numerics.SpanFeatureBounds (atomOwner ⟨8763,by decide⟩) (atomSpan ⟨8763,by decide⟩) (atomLeft ⟨8763,by decide⟩) (atomRight ⟨8763,by decide⟩) := by
  have hs : atomSpan ⟨8763,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8763,by decide⟩ = (⟨3800989889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8763,by decide⟩ = (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8763_0_0j0
  · exact n8763_0_0j1
  · exact n8763_0_0j2
  · exact n8763_0_0j3
  · exact n8763_0_0j4
  · exact n8763_0_0j5
  · exact n8763_0_0j6
  · exact n8763_0_0j7
  · exact n8763_0_0j8
  · exact n8763_0_0j9
  · exact n8763_0_0j10
private theorem n8764_0_0j0 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t0
private theorem n8764_0_0j1 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t1
private theorem n8764_0_0j2 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t2
private theorem n8764_0_0j3 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t3
private theorem n8764_0_0j5 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t5
private theorem n8764_0_0j6 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8764_0_0v (fun _ => activeSpan134) n8764_0_0t6
private theorem n8764_0_0j7 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t7
private theorem n8764_0_0j8 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t8
private theorem n8764_0_0j9 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8764_0_0v (by simp) n8764_0_0t9
private theorem n8764_0_0j4 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8764_valid endpointValue8765_valid endpointPass8764_4
private theorem n8764_0_0j10 : SpanFeatureComponent (atomOwner ⟨8764,by decide⟩) 134 (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) (⟨145,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8764_valid endpointValue8765_valid endpointPass8764_10
theorem atomReplay8764 : Numerics.SpanFeatureBounds (atomOwner ⟨8764,by decide⟩) (atomSpan ⟨8764,by decide⟩) (atomLeft ⟨8764,by decide⟩) (atomRight ⟨8764,by decide⟩) := by
  have hs : atomSpan ⟨8764,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8764,by decide⟩ = (⟨1126233747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8764,by decide⟩ = (⟨145,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8764_0_0j0
  · exact n8764_0_0j1
  · exact n8764_0_0j2
  · exact n8764_0_0j3
  · exact n8764_0_0j4
  · exact n8764_0_0j5
  · exact n8764_0_0j6
  · exact n8764_0_0j7
  · exact n8764_0_0j8
  · exact n8764_0_0j9
  · exact n8764_0_0j10
private theorem n8765_0_0j0 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t0
private theorem n8765_0_0j1 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t1
private theorem n8765_0_0j2 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t2
private theorem n8765_0_0j3 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t3
private theorem n8765_0_0j5 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t5
private theorem n8765_0_0j6 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8765_0_0v (fun _ => activeSpan134) n8765_0_0t6
private theorem n8765_0_0j7 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t7
private theorem n8765_0_0j8 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t8
private theorem n8765_0_0j9 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8765_0_0v (by simp) n8765_0_0t9
private theorem n8765_0_0j4 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8765_valid endpointValue8766_valid endpointPass8765_4
private theorem n8765_0_0j10 : SpanFeatureComponent (atomOwner ⟨8765,by decide⟩) 134 (⟨145,216,by decide,by decide⟩ : ℚ) (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8765_valid endpointValue8766_valid endpointPass8765_10
theorem atomReplay8765 : Numerics.SpanFeatureBounds (atomOwner ⟨8765,by decide⟩) (atomSpan ⟨8765,by decide⟩) (atomLeft ⟨8765,by decide⟩) (atomRight ⟨8765,by decide⟩) := by
  have hs : atomSpan ⟨8765,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8765,by decide⟩ = (⟨145,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8765,by decide⟩ = (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8765_0_0j0
  · exact n8765_0_0j1
  · exact n8765_0_0j2
  · exact n8765_0_0j3
  · exact n8765_0_0j4
  · exact n8765_0_0j5
  · exact n8765_0_0j6
  · exact n8765_0_0j7
  · exact n8765_0_0j8
  · exact n8765_0_0j9
  · exact n8765_0_0j10
private theorem n8766_0_0j0 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t0
private theorem n8766_0_0j1 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t1
private theorem n8766_0_0j2 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t2
private theorem n8766_0_0j3 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t3
private theorem n8766_0_0j5 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t5
private theorem n8766_0_0j6 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8766_0_0v (fun _ => activeSpan134) n8766_0_0t6
private theorem n8766_0_0j7 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t7
private theorem n8766_0_0j8 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t8
private theorem n8766_0_0j9 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8766_0_0v (by simp) n8766_0_0t9
private theorem n8766_0_0j4 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8766_valid endpointValue8767_valid endpointPass8766_4
private theorem n8766_0_0j10 : SpanFeatureComponent (atomOwner ⟨8766,by decide⟩) 134 (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) (⟨28156937,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8766_valid endpointValue8767_valid endpointPass8766_10
theorem atomReplay8766 : Numerics.SpanFeatureBounds (atomOwner ⟨8766,by decide⟩) (atomSpan ⟨8766,by decide⟩) (atomLeft ⟨8766,by decide⟩) (atomRight ⟨8766,by decide⟩) := by
  have hs : atomSpan ⟨8766,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8766,by decide⟩ = (⟨30409097599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8766,by decide⟩ = (⟨28156937,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8766_0_0j0
  · exact n8766_0_0j1
  · exact n8766_0_0j2
  · exact n8766_0_0j3
  · exact n8766_0_0j4
  · exact n8766_0_0j5
  · exact n8766_0_0j6
  · exact n8766_0_0j7
  · exact n8766_0_0j8
  · exact n8766_0_0j9
  · exact n8766_0_0j10
private theorem n8767_0_0j0 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t0
private theorem n8767_0_0j1 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t1
private theorem n8767_0_0j2 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t2
private theorem n8767_0_0j3 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t3
private theorem n8767_0_0j5 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t5
private theorem n8767_0_0j6 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8767_0_0v (fun _ => activeSpan134) n8767_0_0t6
private theorem n8767_0_0j7 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t7
private theorem n8767_0_0j8 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t8
private theorem n8767_0_0j9 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8767_0_0v (by simp) n8767_0_0t9
private theorem n8767_0_0j4 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8767_valid endpointValue8768_valid endpointPass8767_4
private theorem n8767_0_0j10 : SpanFeatureComponent (atomOwner ⟨8767,by decide⟩) 134 (⟨28156937,41943040,by decide,by decide⟩ : ℚ) (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8767_valid endpointValue8768_valid endpointPass8767_10
theorem atomReplay8767 : Numerics.SpanFeatureBounds (atomOwner ⟨8767,by decide⟩) (atomSpan ⟨8767,by decide⟩) (atomLeft ⟨8767,by decide⟩) (atomRight ⟨8767,by decide⟩) := by
  have hs : atomSpan ⟨8767,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8767,by decide⟩ = (⟨28156937,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8767,by decide⟩ = (⟨30409887077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8767_0_0j0
  · exact n8767_0_0j1
  · exact n8767_0_0j2
  · exact n8767_0_0j3
  · exact n8767_0_0j4
  · exact n8767_0_0j5
  · exact n8767_0_0j6
  · exact n8767_0_0j7
  · exact n8767_0_0j8
  · exact n8767_0_0j9
  · exact n8767_0_0j10

theorem replayPart273 : CoversIndices AtomReplayed 8736 8768 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8736 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8736
  · intro h
    exact atomReplay8737
  · intro h
    exact atomReplay8738
  · intro h
    exact atomReplay8739
  · intro h
    exact atomReplay8740
  · intro h
    exact atomReplay8741
  · intro h
    exact atomReplay8742
  · intro h
    exact atomReplay8743
  · intro h
    exact atomReplay8744
  · intro h
    exact atomReplay8745
  · intro h
    exact atomReplay8746
  · intro h
    exact atomReplay8747
  · intro h
    exact atomReplay8748
  · intro h
    exact atomReplay8749
  · intro h
    exact atomReplay8750
  · intro h
    exact atomReplay8751
  · intro h
    exact atomReplay8752
  · intro h
    exact atomReplay8753
  · intro h
    exact atomReplay8754
  · intro h
    exact atomReplay8755
  · intro h
    exact atomReplay8756
  · intro h
    exact atomReplay8757
  · intro h
    exact atomReplay8758
  · intro h
    exact atomReplay8759
  · intro h
    exact atomReplay8760
  · intro h
    exact atomReplay8761
  · intro h
    exact atomReplay8762
  · intro h
    exact atomReplay8763
  · intro h
    exact atomReplay8764
  · intro h
    exact atomReplay8765
  · intro h
    exact atomReplay8766
  · intro h
    exact atomReplay8767
end Frankl.CertificateFeature
