import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part298
import Frankl.CertificateFeatureReplay.Part296
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9536_0_0j0 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t0
private theorem n9536_0_0j1 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t1
private theorem n9536_0_0j2 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t2
private theorem n9536_0_0j3 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t3
private theorem n9536_0_0j5 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t5
private theorem n9536_0_0j6 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9536_0_0v (fun _ => activeSpan135) n9536_0_0t6
private theorem n9536_0_0j7 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t7
private theorem n9536_0_0j8 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t8
private theorem n9536_0_0j9 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9536_0_0v (by simp) n9536_0_0t9
private theorem n9536_0_0j4 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9536_valid endpointValue9537_valid endpointPass9536_4
private theorem n9536_0_0j10 : SpanFeatureComponent (atomOwner ⟨9536,by decide⟩) 135 (⟨60065333,88473600,by decide,by decide⟩ : ℚ) (⟨227806097,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9536_valid endpointValue9537_valid endpointPass9536_10
theorem atomReplay9536 : Numerics.SpanFeatureBounds (atomOwner ⟨9536,by decide⟩) (atomSpan ⟨9536,by decide⟩) (atomLeft ⟨9536,by decide⟩) (atomRight ⟨9536,by decide⟩) := by
  have hs : atomSpan ⟨9536,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9536,by decide⟩ = (⟨60065333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9536,by decide⟩ = (⟨227806097,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9536_0_0j0
  · exact n9536_0_0j1
  · exact n9536_0_0j2
  · exact n9536_0_0j3
  · exact n9536_0_0j4
  · exact n9536_0_0j5
  · exact n9536_0_0j6
  · exact n9536_0_0j7
  · exact n9536_0_0j8
  · exact n9536_0_0j9
  · exact n9536_0_0j10
private theorem n9537_0_0j0 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t0
private theorem n9537_0_0j1 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t1
private theorem n9537_0_0j2 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t2
private theorem n9537_0_0j3 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t3
private theorem n9537_0_0j5 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t5
private theorem n9537_0_0j6 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9537_0_0v (fun _ => activeSpan135) n9537_0_0t6
private theorem n9537_0_0j7 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t7
private theorem n9537_0_0j8 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t8
private theorem n9537_0_0j9 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9537_0_0v (by simp) n9537_0_0t9
private theorem n9537_0_0j4 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9537_valid endpointValue9538_valid endpointPass9537_4
private theorem n9537_0_0j10 : SpanFeatureComponent (atomOwner ⟨9537,by decide⟩) 135 (⟨227806097,335544320,by decide,by decide⟩ : ℚ) (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9537_valid endpointValue9538_valid endpointPass9537_10
theorem atomReplay9537 : Numerics.SpanFeatureBounds (atomOwner ⟨9537,by decide⟩) (atomSpan ⟨9537,by decide⟩) (atomLeft ⟨9537,by decide⟩) (atomRight ⟨9537,by decide⟩) := by
  have hs : atomSpan ⟨9537,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9537,by decide⟩ = (⟨227806097,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9537,by decide⟩ = (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9537_0_0j0
  · exact n9537_0_0j1
  · exact n9537_0_0j2
  · exact n9537_0_0j3
  · exact n9537_0_0j4
  · exact n9537_0_0j5
  · exact n9537_0_0j6
  · exact n9537_0_0j7
  · exact n9537_0_0j8
  · exact n9537_0_0j9
  · exact n9537_0_0j10
private theorem n9538_0_0j0 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t0
private theorem n9538_0_0j1 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t1
private theorem n9538_0_0j2 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t2
private theorem n9538_0_0j3 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t3
private theorem n9538_0_0j5 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t5
private theorem n9538_0_0j6 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9538_0_0v (fun _ => activeSpan135) n9538_0_0t6
private theorem n9538_0_0j7 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t7
private theorem n9538_0_0j8 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t8
private theorem n9538_0_0j9 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9538_0_0v (by simp) n9538_0_0t9
private theorem n9538_0_0j4 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9538_valid endpointValue9539_valid endpointPass9538_4
private theorem n9538_0_0j10 : SpanFeatureComponent (atomOwner ⟨9538,by decide⟩) 135 (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9538_valid endpointValue9539_valid endpointPass9538_10
theorem atomReplay9538 : Numerics.SpanFeatureBounds (atomOwner ⟨9538,by decide⟩) (atomSpan ⟨9538,by decide⟩) (atomLeft ⟨9538,by decide⟩) (atomRight ⟨9538,by decide⟩) := by
  have hs : atomSpan ⟨9538,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9538,by decide⟩ = (⟨3844274347,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9538,by decide⟩ = (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9538_0_0j0
  · exact n9538_0_0j1
  · exact n9538_0_0j2
  · exact n9538_0_0j3
  · exact n9538_0_0j4
  · exact n9538_0_0j5
  · exact n9538_0_0j6
  · exact n9538_0_0j7
  · exact n9538_0_0j8
  · exact n9538_0_0j9
  · exact n9538_0_0j10
private theorem n9539_0_0j0 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t0
private theorem n9539_0_0j1 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t1
private theorem n9539_0_0j2 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t2
private theorem n9539_0_0j3 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t3
private theorem n9539_0_0j5 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t5
private theorem n9539_0_0j6 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9539_0_0v (fun _ => activeSpan135) n9539_0_0t6
private theorem n9539_0_0j7 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t7
private theorem n9539_0_0j8 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t8
private theorem n9539_0_0j9 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9539_0_0v (by simp) n9539_0_0t9
private theorem n9539_0_0j4 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9539_valid endpointValue9540_valid endpointPass9539_4
private theorem n9539_0_0j10 : SpanFeatureComponent (atomOwner ⟨9539,by decide⟩) 135 (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) (⟨3559599,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9539_valid endpointValue9540_valid endpointPass9539_10
theorem atomReplay9539 : Numerics.SpanFeatureBounds (atomOwner ⟨9539,by decide⟩) (atomSpan ⟨9539,by decide⟩) (atomLeft ⟨9539,by decide⟩) (atomRight ⟨9539,by decide⟩) := by
  have hs : atomSpan ⟨9539,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9539,by decide⟩ = (⟨30754565533,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9539,by decide⟩ = (⟨3559599,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9539_0_0j0
  · exact n9539_0_0j1
  · exact n9539_0_0j2
  · exact n9539_0_0j3
  · exact n9539_0_0j4
  · exact n9539_0_0j5
  · exact n9539_0_0j6
  · exact n9539_0_0j7
  · exact n9539_0_0j8
  · exact n9539_0_0j9
  · exact n9539_0_0j10
private theorem n9540_0_0j0 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t0
private theorem n9540_0_0j1 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t1
private theorem n9540_0_0j2 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t2
private theorem n9540_0_0j3 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t3
private theorem n9540_0_0j5 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t5
private theorem n9540_0_0j6 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9540_0_0v (fun _ => activeSpan135) n9540_0_0t6
private theorem n9540_0_0j7 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t7
private theorem n9540_0_0j8 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t8
private theorem n9540_0_0j9 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9540_0_0v (by simp) n9540_0_0t9
private theorem n9540_0_0j4 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9540_valid endpointValue9541_valid endpointPass9540_4
private theorem n9540_0_0j10 : SpanFeatureComponent (atomOwner ⟨9540,by decide⟩) 135 (⟨3559599,5242880,by decide,by decide⟩ : ℚ) (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9540_valid endpointValue9541_valid endpointPass9540_10
theorem atomReplay9540 : Numerics.SpanFeatureBounds (atomOwner ⟨9540,by decide⟩) (atomSpan ⟨9540,by decide⟩) (atomLeft ⟨9540,by decide⟩) (atomRight ⟨9540,by decide⟩) := by
  have hs : atomSpan ⟨9540,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9540,by decide⟩ = (⟨3559599,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9540,by decide⟩ = (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9540_0_0j0
  · exact n9540_0_0j1
  · exact n9540_0_0j2
  · exact n9540_0_0j3
  · exact n9540_0_0j4
  · exact n9540_0_0j5
  · exact n9540_0_0j6
  · exact n9540_0_0j7
  · exact n9540_0_0j8
  · exact n9540_0_0j9
  · exact n9540_0_0j10
private theorem n9541_0_0j0 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t0
private theorem n9541_0_0j1 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t1
private theorem n9541_0_0j2 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t2
private theorem n9541_0_0j3 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t3
private theorem n9541_0_0j5 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t5
private theorem n9541_0_0j6 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9541_0_0v (fun _ => activeSpan135) n9541_0_0t6
private theorem n9541_0_0j7 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t7
private theorem n9541_0_0j8 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t8
private theorem n9541_0_0j9 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9541_0_0v (by simp) n9541_0_0t9
private theorem n9541_0_0j4 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9541_valid endpointValue9542_valid endpointPass9541_4
private theorem n9541_0_0j10 : SpanFeatureComponent (atomOwner ⟨9541,by decide⟩) 135 (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) (⟨153778361,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9541_valid endpointValue9542_valid endpointPass9541_10
theorem atomReplay9541 : Numerics.SpanFeatureBounds (atomOwner ⟨9541,by decide⟩) (atomSpan ⟨9541,by decide⟩) (atomLeft ⟨9541,by decide⟩) (atomRight ⟨9541,by decide⟩) := by
  have hs : atomSpan ⟨9541,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9541,by decide⟩ = (⟨30755304251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9541,by decide⟩ = (⟨153778361,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9541_0_0j0
  · exact n9541_0_0j1
  · exact n9541_0_0j2
  · exact n9541_0_0j3
  · exact n9541_0_0j4
  · exact n9541_0_0j5
  · exact n9541_0_0j6
  · exact n9541_0_0j7
  · exact n9541_0_0j8
  · exact n9541_0_0j9
  · exact n9541_0_0j10
private theorem n9542_0_0j0 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t0
private theorem n9542_0_0j1 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t1
private theorem n9542_0_0j2 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t2
private theorem n9542_0_0j3 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t3
private theorem n9542_0_0j5 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t5
private theorem n9542_0_0j6 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9542_0_0v (fun _ => activeSpan135) n9542_0_0t6
private theorem n9542_0_0j7 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t7
private theorem n9542_0_0j8 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t8
private theorem n9542_0_0j9 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9542_0_0v (by simp) n9542_0_0t9
private theorem n9542_0_0j4 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9542_valid endpointValue9543_valid endpointPass9542_4
private theorem n9542_0_0j10 : SpanFeatureComponent (atomOwner ⟨9542,by decide⟩) 135 (⟨153778361,226492416,by decide,by decide⟩ : ℚ) (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9542_valid endpointValue9543_valid endpointPass9542_10
theorem atomReplay9542 : Numerics.SpanFeatureBounds (atomOwner ⟨9542,by decide⟩) (atomSpan ⟨9542,by decide⟩) (atomLeft ⟨9542,by decide⟩) (atomRight ⟨9542,by decide⟩) := by
  have hs : atomSpan ⟨9542,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9542,by decide⟩ = (⟨153778361,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9542,by decide⟩ = (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9542_0_0j0
  · exact n9542_0_0j1
  · exact n9542_0_0j2
  · exact n9542_0_0j3
  · exact n9542_0_0j4
  · exact n9542_0_0j5
  · exact n9542_0_0j6
  · exact n9542_0_0j7
  · exact n9542_0_0j8
  · exact n9542_0_0j9
  · exact n9542_0_0j10
private theorem n9543_0_0j0 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t0
private theorem n9543_0_0j1 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t1
private theorem n9543_0_0j2 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t2
private theorem n9543_0_0j3 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t3
private theorem n9543_0_0j5 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t5
private theorem n9543_0_0j6 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9543_0_0v (fun _ => activeSpan135) n9543_0_0t6
private theorem n9543_0_0j7 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t7
private theorem n9543_0_0j8 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t8
private theorem n9543_0_0j9 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9543_0_0v (by simp) n9543_0_0t9
private theorem n9543_0_0j4 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9543_valid endpointValue9544_valid endpointPass9543_4
private theorem n9543_0_0j10 : SpanFeatureComponent (atomOwner ⟨9543,by decide⟩) 135 (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) (⟨938611,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9543_valid endpointValue9544_valid endpointPass9543_10
theorem atomReplay9543 : Numerics.SpanFeatureBounds (atomOwner ⟨9543,by decide⟩) (atomSpan ⟨9543,by decide⟩) (atomLeft ⟨9543,by decide⟩) (atomRight ⟨9543,by decide⟩) := by
  have hs : atomSpan ⟨9543,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9543,by decide⟩ = (⟨1139112563,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9543,by decide⟩ = (⟨938611,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9543_0_0j0
  · exact n9543_0_0j1
  · exact n9543_0_0j2
  · exact n9543_0_0j3
  · exact n9543_0_0j4
  · exact n9543_0_0j5
  · exact n9543_0_0j6
  · exact n9543_0_0j7
  · exact n9543_0_0j8
  · exact n9543_0_0j9
  · exact n9543_0_0j10
private theorem n9544_0_0j0 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t0
private theorem n9544_0_0j1 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t1
private theorem n9544_0_0j2 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t2
private theorem n9544_0_0j3 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t3
private theorem n9544_0_0j5 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t5
private theorem n9544_0_0j6 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9544_0_0v (fun _ => activeSpan135) n9544_0_0t6
private theorem n9544_0_0j7 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t7
private theorem n9544_0_0j8 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t8
private theorem n9544_0_0j9 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9544_0_0v (by simp) n9544_0_0t9
private theorem n9544_0_0j4 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9544_valid endpointValue9545_valid endpointPass9544_4
private theorem n9544_0_0j10 : SpanFeatureComponent (atomOwner ⟨9544,by decide⟩) 135 (⟨938611,1382400,by decide,by decide⟩ : ℚ) (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9544_valid endpointValue9545_valid endpointPass9544_10
theorem atomReplay9544 : Numerics.SpanFeatureBounds (atomOwner ⟨9544,by decide⟩) (atomSpan ⟨9544,by decide⟩) (atomLeft ⟨9544,by decide⟩) (atomRight ⟨9544,by decide⟩) := by
  have hs : atomSpan ⟨9544,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9544,by decide⟩ = (⟨938611,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9544,by decide⟩ = (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9544_0_0j0
  · exact n9544_0_0j1
  · exact n9544_0_0j2
  · exact n9544_0_0j3
  · exact n9544_0_0j4
  · exact n9544_0_0j5
  · exact n9544_0_0j6
  · exact n9544_0_0j7
  · exact n9544_0_0j8
  · exact n9544_0_0j9
  · exact n9544_0_0j10
private theorem n9545_0_0j0 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t0
private theorem n9545_0_0j1 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t1
private theorem n9545_0_0j2 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t2
private theorem n9545_0_0j3 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t3
private theorem n9545_0_0j5 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t5
private theorem n9545_0_0j6 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9545_0_0v (fun _ => activeSpan135) n9545_0_0t6
private theorem n9545_0_0j7 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t7
private theorem n9545_0_0j8 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t8
private theorem n9545_0_0j9 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9545_0_0v (by simp) n9545_0_0t9
private theorem n9545_0_0j4 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9545_valid endpointValue9546_valid endpointPass9545_4
private theorem n9545_0_0j10 : SpanFeatureComponent (atomOwner ⟨9545,by decide⟩) 135 (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) (⟨142394141,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9545_valid endpointValue9546_valid endpointPass9545_10
theorem atomReplay9545 : Numerics.SpanFeatureBounds (atomOwner ⟨9545,by decide⟩) (atomSpan ⟨9545,by decide⟩) (atomLeft ⟨9545,by decide⟩) (atomRight ⟨9545,by decide⟩) := by
  have hs : atomSpan ⟨9545,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9545,by decide⟩ = (⟨6151354067,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9545,by decide⟩ = (⟨142394141,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9545_0_0j0
  · exact n9545_0_0j1
  · exact n9545_0_0j2
  · exact n9545_0_0j3
  · exact n9545_0_0j4
  · exact n9545_0_0j5
  · exact n9545_0_0j6
  · exact n9545_0_0j7
  · exact n9545_0_0j8
  · exact n9545_0_0j9
  · exact n9545_0_0j10
private theorem n9546_0_0j0 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t0
private theorem n9546_0_0j1 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t1
private theorem n9546_0_0j2 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t2
private theorem n9546_0_0j3 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t3
private theorem n9546_0_0j5 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t5
private theorem n9546_0_0j6 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9546_0_0v (fun _ => activeSpan135) n9546_0_0t6
private theorem n9546_0_0j7 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t7
private theorem n9546_0_0j8 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t8
private theorem n9546_0_0j9 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9546_0_0v (by simp) n9546_0_0t9
private theorem n9546_0_0j4 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9546_valid endpointValue9547_valid endpointPass9546_4
private theorem n9546_0_0j10 : SpanFeatureComponent (atomOwner ⟨9546,by decide⟩) 135 (⟨142394141,209715200,by decide,by decide⟩ : ℚ) (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9546_valid endpointValue9547_valid endpointPass9546_10
theorem atomReplay9546 : Numerics.SpanFeatureBounds (atomOwner ⟨9546,by decide⟩) (atomSpan ⟨9546,by decide⟩) (atomLeft ⟨9546,by decide⟩) (atomRight ⟨9546,by decide⟩) := by
  have hs : atomSpan ⟨9546,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9546,by decide⟩ = (⟨142394141,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9546,by decide⟩ = (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9546_0_0j0
  · exact n9546_0_0j1
  · exact n9546_0_0j2
  · exact n9546_0_0j3
  · exact n9546_0_0j4
  · exact n9546_0_0j5
  · exact n9546_0_0j6
  · exact n9546_0_0j7
  · exact n9546_0_0j8
  · exact n9546_0_0j9
  · exact n9546_0_0j10
private theorem n9547_0_0j0 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t0
private theorem n9547_0_0j1 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t1
private theorem n9547_0_0j2 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t2
private theorem n9547_0_0j3 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t3
private theorem n9547_0_0j5 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t5
private theorem n9547_0_0j6 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9547_0_0v (fun _ => activeSpan135) n9547_0_0t6
private theorem n9547_0_0j7 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t7
private theorem n9547_0_0j8 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t8
private theorem n9547_0_0j9 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9547_0_0v (by simp) n9547_0_0t9
private theorem n9547_0_0j4 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9547_valid endpointValue9548_valid endpointPass9547_4
private theorem n9547_0_0j10 : SpanFeatureComponent (atomOwner ⟨9547,by decide⟩) 135 (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) (⟨480591559,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9547_valid endpointValue9548_valid endpointPass9547_10
theorem atomReplay9547 : Numerics.SpanFeatureBounds (atomOwner ⟨9547,by decide⟩) (atomSpan ⟨9547,by decide⟩) (atomLeft ⟨9547,by decide⟩) (atomRight ⟨9547,by decide⟩) := by
  have hs : atomSpan ⟨9547,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9547,by decide⟩ = (⟨6151499521,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9547,by decide⟩ = (⟨480591559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9547_0_0j0
  · exact n9547_0_0j1
  · exact n9547_0_0j2
  · exact n9547_0_0j3
  · exact n9547_0_0j4
  · exact n9547_0_0j5
  · exact n9547_0_0j6
  · exact n9547_0_0j7
  · exact n9547_0_0j8
  · exact n9547_0_0j9
  · exact n9547_0_0j10
private theorem n9548_0_0j0 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t0
private theorem n9548_0_0j1 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t1
private theorem n9548_0_0j2 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t2
private theorem n9548_0_0j3 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t3
private theorem n9548_0_0j5 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t5
private theorem n9548_0_0j6 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9548_0_0v (fun _ => activeSpan135) n9548_0_0t6
private theorem n9548_0_0j7 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t7
private theorem n9548_0_0j8 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t8
private theorem n9548_0_0j9 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9548_0_0v (by simp) n9548_0_0t9
private theorem n9548_0_0j4 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9548_valid endpointValue9549_valid endpointPass9548_4
private theorem n9548_0_0j10 : SpanFeatureComponent (atomOwner ⟨9548,by decide⟩) 135 (⟨480591559,707788800,by decide,by decide⟩ : ℚ) (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9548_valid endpointValue9549_valid endpointPass9548_10
theorem atomReplay9548 : Numerics.SpanFeatureBounds (atomOwner ⟨9548,by decide⟩) (atomSpan ⟨9548,by decide⟩) (atomLeft ⟨9548,by decide⟩) (atomRight ⟨9548,by decide⟩) := by
  have hs : atomSpan ⟨9548,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9548,by decide⟩ = (⟨480591559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9548,by decide⟩ = (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9548_0_0j0
  · exact n9548_0_0j1
  · exact n9548_0_0j2
  · exact n9548_0_0j3
  · exact n9548_0_0j4
  · exact n9548_0_0j5
  · exact n9548_0_0j6
  · exact n9548_0_0j7
  · exact n9548_0_0j8
  · exact n9548_0_0j9
  · exact n9548_0_0j10
private theorem n9549_0_0j0 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t0
private theorem n9549_0_0j1 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t1
private theorem n9549_0_0j2 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t2
private theorem n9549_0_0j3 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t3
private theorem n9549_0_0j5 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t5
private theorem n9549_0_0j6 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9549_0_0v (fun _ => activeSpan135) n9549_0_0t6
private theorem n9549_0_0j7 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t7
private theorem n9549_0_0j8 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t8
private theorem n9549_0_0j9 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9549_0_0v (by simp) n9549_0_0t9
private theorem n9549_0_0j4 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9549_valid endpointValue9550_valid endpointPass9549_4
private theorem n9549_0_0j10 : SpanFeatureComponent (atomOwner ⟨9549,by decide⟩) 135 (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9549_valid endpointValue9550_valid endpointPass9549_10
theorem atomReplay9549 : Numerics.SpanFeatureBounds (atomOwner ⟨9549,by decide⟩) (atomSpan ⟨9549,by decide⟩) (atomLeft ⟨9549,by decide⟩) (atomRight ⟨9549,by decide⟩) := by
  have hs : atomSpan ⟨9549,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9549,by decide⟩ = (⟨1139193369,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9549,by decide⟩ = (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9549_0_0j0
  · exact n9549_0_0j1
  · exact n9549_0_0j2
  · exact n9549_0_0j3
  · exact n9549_0_0j4
  · exact n9549_0_0j5
  · exact n9549_0_0j6
  · exact n9549_0_0j7
  · exact n9549_0_0j8
  · exact n9549_0_0j9
  · exact n9549_0_0j10
private theorem n9550_0_0j0 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t0
private theorem n9550_0_0j1 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t1
private theorem n9550_0_0j2 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t2
private theorem n9550_0_0j3 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t3
private theorem n9550_0_0j5 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t5
private theorem n9550_0_0j6 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9550_0_0v (fun _ => activeSpan135) n9550_0_0t6
private theorem n9550_0_0j7 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t7
private theorem n9550_0_0j8 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t8
private theorem n9550_0_0j9 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9550_0_0v (by simp) n9550_0_0t9
private theorem n9550_0_0j4 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9550_valid endpointValue9551_valid endpointPass9550_4
private theorem n9550_0_0j10 : SpanFeatureComponent (atomOwner ⟨9550,by decide⟩) 135 (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9550_valid endpointValue9551_valid endpointPass9550_10
theorem atomReplay9550 : Numerics.SpanFeatureBounds (atomOwner ⟨9550,by decide⟩) (atomSpan ⟨9550,by decide⟩) (atomLeft ⟨9550,by decide⟩) (atomRight ⟨9550,by decide⟩) := by
  have hs : atomSpan ⟨9550,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9550,by decide⟩ = (⟨768964529,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9550,by decide⟩ = (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9550_0_0j0
  · exact n9550_0_0j1
  · exact n9550_0_0j2
  · exact n9550_0_0j3
  · exact n9550_0_0j4
  · exact n9550_0_0j5
  · exact n9550_0_0j6
  · exact n9550_0_0j7
  · exact n9550_0_0j8
  · exact n9550_0_0j9
  · exact n9550_0_0j10
private theorem n9551_0_0j0 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t0
private theorem n9551_0_0j1 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t1
private theorem n9551_0_0j2 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t2
private theorem n9551_0_0j3 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t3
private theorem n9551_0_0j5 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t5
private theorem n9551_0_0j6 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9551_0_0v (fun _ => activeSpan135) n9551_0_0t6
private theorem n9551_0_0j7 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t7
private theorem n9551_0_0j8 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t8
private theorem n9551_0_0j9 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9551_0_0v (by simp) n9551_0_0t9
private theorem n9551_0_0j4 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9551_valid endpointValue9552_valid endpointPass9551_4
private theorem n9551_0_0j10 : SpanFeatureComponent (atomOwner ⟨9551,by decide⟩) 135 (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) (⟨445013,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9551_valid endpointValue9552_valid endpointPass9551_10
theorem atomReplay9551 : Numerics.SpanFeatureBounds (atomOwner ⟨9551,by decide⟩) (atomSpan ⟨9551,by decide⟩) (atomLeft ⟨9551,by decide⟩) (atomRight ⟨9551,by decide⟩) := by
  have hs : atomSpan ⟨9551,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9551,by decide⟩ = (⟨30758940361,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9551,by decide⟩ = (⟨445013,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9551_0_0j0
  · exact n9551_0_0j1
  · exact n9551_0_0j2
  · exact n9551_0_0j3
  · exact n9551_0_0j4
  · exact n9551_0_0j5
  · exact n9551_0_0j6
  · exact n9551_0_0j7
  · exact n9551_0_0j8
  · exact n9551_0_0j9
  · exact n9551_0_0j10
private theorem n9552_0_0j0 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t0
private theorem n9552_0_0j1 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t1
private theorem n9552_0_0j2 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t2
private theorem n9552_0_0j3 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t3
private theorem n9552_0_0j5 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t5
private theorem n9552_0_0j6 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9552_0_0v (fun _ => activeSpan135) n9552_0_0t6
private theorem n9552_0_0j7 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t7
private theorem n9552_0_0j8 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t8
private theorem n9552_0_0j9 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9552_0_0v (by simp) n9552_0_0t9
private theorem n9552_0_0j4 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9552_valid endpointValue9553_valid endpointPass9552_4
private theorem n9552_0_0j10 : SpanFeatureComponent (atomOwner ⟨9552,by decide⟩) 135 (⟨445013,655360,by decide,by decide⟩ : ℚ) (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9552_valid endpointValue9553_valid endpointPass9552_10
theorem atomReplay9552 : Numerics.SpanFeatureBounds (atomOwner ⟨9552,by decide⟩) (atomSpan ⟨9552,by decide⟩) (atomLeft ⟨9552,by decide⟩) (atomRight ⟨9552,by decide⟩) := by
  have hs : atomSpan ⟨9552,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9552,by decide⟩ = (⟨445013,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9552,by decide⟩ = (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9552_0_0j0
  · exact n9552_0_0j1
  · exact n9552_0_0j2
  · exact n9552_0_0j3
  · exact n9552_0_0j4
  · exact n9552_0_0j5
  · exact n9552_0_0j6
  · exact n9552_0_0j7
  · exact n9552_0_0j8
  · exact n9552_0_0j9
  · exact n9552_0_0j10
private theorem n9553_0_0j0 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t0
private theorem n9553_0_0j1 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t1
private theorem n9553_0_0j2 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t2
private theorem n9553_0_0j3 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t3
private theorem n9553_0_0j5 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t5
private theorem n9553_0_0j6 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9553_0_0v (fun _ => activeSpan135) n9553_0_0t6
private theorem n9553_0_0j7 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t7
private theorem n9553_0_0j8 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t8
private theorem n9553_0_0j9 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9553_0_0v (by simp) n9553_0_0t9
private theorem n9553_0_0j4 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9553_valid endpointValue9554_valid endpointPass9553_4
private theorem n9553_0_0j10 : SpanFeatureComponent (atomOwner ⟨9553,by decide⟩) 135 (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9553_valid endpointValue9554_valid endpointPass9553_10
theorem atomReplay9553 : Numerics.SpanFeatureBounds (atomOwner ⟨9553,by decide⟩) (atomSpan ⟨9553,by decide⟩) (atomLeft ⟨9553,by decide⟩) (atomRight ⟨9553,by decide⟩) := by
  have hs : atomSpan ⟨9553,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9553,by decide⟩ = (⟨30759655751,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9553,by decide⟩ = (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9553_0_0j0
  · exact n9553_0_0j1
  · exact n9553_0_0j2
  · exact n9553_0_0j3
  · exact n9553_0_0j4
  · exact n9553_0_0j5
  · exact n9553_0_0j6
  · exact n9553_0_0j7
  · exact n9553_0_0j8
  · exact n9553_0_0j9
  · exact n9553_0_0j10
private theorem n9554_0_0j0 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t0
private theorem n9554_0_0j1 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t1
private theorem n9554_0_0j2 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t2
private theorem n9554_0_0j3 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t3
private theorem n9554_0_0j5 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t5
private theorem n9554_0_0j6 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9554_0_0v (fun _ => activeSpan135) n9554_0_0t6
private theorem n9554_0_0j7 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t7
private theorem n9554_0_0j8 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t8
private theorem n9554_0_0j9 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9554_0_0v (by simp) n9554_0_0t9
private theorem n9554_0_0j4 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9554_valid endpointValue9555_valid endpointPass9554_4
private theorem n9554_0_0j10 : SpanFeatureComponent (atomOwner ⟨9554,by decide⟩) 135 (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) (⟨227854571,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9554_valid endpointValue9555_valid endpointPass9554_10
theorem atomReplay9554 : Numerics.SpanFeatureBounds (atomOwner ⟨9554,by decide⟩) (atomSpan ⟨9554,by decide⟩) (atomLeft ⟨9554,by decide⟩) (atomRight ⟨9554,by decide⟩) := by
  have hs : atomSpan ⟨9554,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9554,by decide⟩ = (⟨3845001491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9554,by decide⟩ = (⟨227854571,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9554_0_0j0
  · exact n9554_0_0j1
  · exact n9554_0_0j2
  · exact n9554_0_0j3
  · exact n9554_0_0j4
  · exact n9554_0_0j5
  · exact n9554_0_0j6
  · exact n9554_0_0j7
  · exact n9554_0_0j8
  · exact n9554_0_0j9
  · exact n9554_0_0j10
private theorem n9555_0_0j0 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t0
private theorem n9555_0_0j1 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t1
private theorem n9555_0_0j2 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t2
private theorem n9555_0_0j3 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t3
private theorem n9555_0_0j5 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t5
private theorem n9555_0_0j6 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9555_0_0v (fun _ => activeSpan135) n9555_0_0t6
private theorem n9555_0_0j7 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t7
private theorem n9555_0_0j8 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t8
private theorem n9555_0_0j9 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9555_0_0v (by simp) n9555_0_0t9
private theorem n9555_0_0j4 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9555_valid endpointValue9556_valid endpointPass9555_4
private theorem n9555_0_0j10 : SpanFeatureComponent (atomOwner ⟨9555,by decide⟩) 135 (⟨227854571,335544320,by decide,by decide⟩ : ℚ) (⟨480636269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9555_valid endpointValue9556_valid endpointPass9555_10
theorem atomReplay9555 : Numerics.SpanFeatureBounds (atomOwner ⟨9555,by decide⟩) (atomSpan ⟨9555,by decide⟩) (atomLeft ⟨9555,by decide⟩) (atomRight ⟨9555,by decide⟩) := by
  have hs : atomSpan ⟨9555,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9555,by decide⟩ = (⟨227854571,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9555,by decide⟩ = (⟨480636269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9555_0_0j0
  · exact n9555_0_0j1
  · exact n9555_0_0j2
  · exact n9555_0_0j3
  · exact n9555_0_0j4
  · exact n9555_0_0j5
  · exact n9555_0_0j6
  · exact n9555_0_0j7
  · exact n9555_0_0j8
  · exact n9555_0_0j9
  · exact n9555_0_0j10
private theorem n9556_0_0j0 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t0
private theorem n9556_0_0j1 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t1
private theorem n9556_0_0j2 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t2
private theorem n9556_0_0j3 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t3
private theorem n9556_0_0j5 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t5
private theorem n9556_0_0j6 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9556_0_0v (fun _ => activeSpan135) n9556_0_0t6
private theorem n9556_0_0j7 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t7
private theorem n9556_0_0j8 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t8
private theorem n9556_0_0j9 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9556_0_0v (by simp) n9556_0_0t9
private theorem n9556_0_0j4 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9556_valid endpointValue9557_valid endpointPass9556_4
private theorem n9556_0_0j10 : SpanFeatureComponent (atomOwner ⟨9556,by decide⟩) 135 (⟨480636269,707788800,by decide,by decide⟩ : ℚ) (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9556_valid endpointValue9557_valid endpointPass9556_10
theorem atomReplay9556 : Numerics.SpanFeatureBounds (atomOwner ⟨9556,by decide⟩) (atomSpan ⟨9556,by decide⟩) (atomLeft ⟨9556,by decide⟩) (atomRight ⟨9556,by decide⟩) := by
  have hs : atomSpan ⟨9556,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9556,by decide⟩ = (⟨480636269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9556,by decide⟩ = (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9556_0_0j0
  · exact n9556_0_0j1
  · exact n9556_0_0j2
  · exact n9556_0_0j3
  · exact n9556_0_0j4
  · exact n9556_0_0j5
  · exact n9556_0_0j6
  · exact n9556_0_0j7
  · exact n9556_0_0j8
  · exact n9556_0_0j9
  · exact n9556_0_0j10
private theorem n9557_0_0j0 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t0
private theorem n9557_0_0j1 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t1
private theorem n9557_0_0j2 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t2
private theorem n9557_0_0j3 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t3
private theorem n9557_0_0j5 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t5
private theorem n9557_0_0j6 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9557_0_0v (fun _ => activeSpan135) n9557_0_0t6
private theorem n9557_0_0j7 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t7
private theorem n9557_0_0j8 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t8
private theorem n9557_0_0j9 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9557_0_0v (by simp) n9557_0_0t9
private theorem n9557_0_0j4 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9557_valid endpointValue9558_valid endpointPass9557_4
private theorem n9557_0_0j10 : SpanFeatureComponent (atomOwner ⟨9557,by decide⟩) 135 (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) (⟨142414011,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9557_valid endpointValue9558_valid endpointPass9557_10
theorem atomReplay9557 : Numerics.SpanFeatureBounds (atomOwner ⟨9557,by decide⟩) (atomSpan ⟨9557,by decide⟩) (atomLeft ⟨9557,by decide⟩) (atomRight ⟨9557,by decide⟩) := by
  have hs : atomSpan ⟨9557,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9557,by decide⟩ = (⟨6152214863,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9557,by decide⟩ = (⟨142414011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9557_0_0j0
  · exact n9557_0_0j1
  · exact n9557_0_0j2
  · exact n9557_0_0j3
  · exact n9557_0_0j4
  · exact n9557_0_0j5
  · exact n9557_0_0j6
  · exact n9557_0_0j7
  · exact n9557_0_0j8
  · exact n9557_0_0j9
  · exact n9557_0_0j10
private theorem n9558_0_0j0 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t0
private theorem n9558_0_0j1 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t1
private theorem n9558_0_0j2 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t2
private theorem n9558_0_0j3 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t3
private theorem n9558_0_0j5 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t5
private theorem n9558_0_0j6 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9558_0_0v (fun _ => activeSpan135) n9558_0_0t6
private theorem n9558_0_0j7 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t7
private theorem n9558_0_0j8 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t8
private theorem n9558_0_0j9 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9558_0_0v (by simp) n9558_0_0t9
private theorem n9558_0_0j4 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9558_valid endpointValue9559_valid endpointPass9558_4
private theorem n9558_0_0j10 : SpanFeatureComponent (atomOwner ⟨9558,by decide⟩) 135 (⟨142414011,209715200,by decide,by decide⟩ : ℚ) (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9558_valid endpointValue9559_valid endpointPass9558_10
theorem atomReplay9558 : Numerics.SpanFeatureBounds (atomOwner ⟨9558,by decide⟩) (atomSpan ⟨9558,by decide⟩) (atomLeft ⟨9558,by decide⟩) (atomRight ⟨9558,by decide⟩) := by
  have hs : atomSpan ⟨9558,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9558,by decide⟩ = (⟨142414011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9558,by decide⟩ = (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9558_0_0j0
  · exact n9558_0_0j1
  · exact n9558_0_0j2
  · exact n9558_0_0j3
  · exact n9558_0_0j4
  · exact n9558_0_0j5
  · exact n9558_0_0j6
  · exact n9558_0_0j7
  · exact n9558_0_0j8
  · exact n9558_0_0j9
  · exact n9558_0_0j10
private theorem n9559_0_0j0 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t0
private theorem n9559_0_0j1 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t1
private theorem n9559_0_0j2 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t2
private theorem n9559_0_0j3 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t3
private theorem n9559_0_0j5 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t5
private theorem n9559_0_0j6 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9559_0_0v (fun _ => activeSpan135) n9559_0_0t6
private theorem n9559_0_0j7 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t7
private theorem n9559_0_0j8 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t8
private theorem n9559_0_0j9 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9559_0_0v (by simp) n9559_0_0t9
private theorem n9559_0_0j4 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9559_valid endpointValue9560_valid endpointPass9559_4
private theorem n9559_0_0j10 : SpanFeatureComponent (atomOwner ⟨9559,by decide⟩) 135 (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) (⟨1502057,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9559_valid endpointValue9560_valid endpointPass9559_10
theorem atomReplay9559 : Numerics.SpanFeatureBounds (atomOwner ⟨9559,by decide⟩) (atomSpan ⟨9559,by decide⟩) (atomLeft ⟨9559,by decide⟩) (atomRight ⟨9559,by decide⟩) := by
  have hs : atomSpan ⟨9559,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9559,by decide⟩ = (⟨30761777393,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9559,by decide⟩ = (⟨1502057,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9559_0_0j0
  · exact n9559_0_0j1
  · exact n9559_0_0j2
  · exact n9559_0_0j3
  · exact n9559_0_0j4
  · exact n9559_0_0j5
  · exact n9559_0_0j6
  · exact n9559_0_0j7
  · exact n9559_0_0j8
  · exact n9559_0_0j9
  · exact n9559_0_0j10
private theorem n9560_0_0j0 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t0
private theorem n9560_0_0j1 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t1
private theorem n9560_0_0j2 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t2
private theorem n9560_0_0j3 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t3
private theorem n9560_0_0j5 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t5
private theorem n9560_0_0j6 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9560_0_0v (fun _ => activeSpan135) n9560_0_0t6
private theorem n9560_0_0j7 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t7
private theorem n9560_0_0j8 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t8
private theorem n9560_0_0j9 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9560_0_0v (by simp) n9560_0_0t9
private theorem n9560_0_0j4 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9560_valid endpointValue9561_valid endpointPass9560_4
private theorem n9560_0_0j10 : SpanFeatureComponent (atomOwner ⟨9560,by decide⟩) 135 (⟨1502057,2211840,by decide,by decide⟩ : ℚ) (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9560_valid endpointValue9561_valid endpointPass9560_10
theorem atomReplay9560 : Numerics.SpanFeatureBounds (atomOwner ⟨9560,by decide⟩) (atomSpan ⟨9560,by decide⟩) (atomLeft ⟨9560,by decide⟩) (atomRight ⟨9560,by decide⟩) := by
  have hs : atomSpan ⟨9560,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9560,by decide⟩ = (⟨1502057,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9560,by decide⟩ = (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9560_0_0j0
  · exact n9560_0_0j1
  · exact n9560_0_0j2
  · exact n9560_0_0j3
  · exact n9560_0_0j4
  · exact n9560_0_0j5
  · exact n9560_0_0j6
  · exact n9560_0_0j7
  · exact n9560_0_0j8
  · exact n9560_0_0j9
  · exact n9560_0_0j10
private theorem n9561_0_0j0 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t0
private theorem n9561_0_0j1 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t1
private theorem n9561_0_0j2 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t2
private theorem n9561_0_0j3 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t3
private theorem n9561_0_0j5 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t5
private theorem n9561_0_0j6 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9561_0_0v (fun _ => activeSpan135) n9561_0_0t6
private theorem n9561_0_0j7 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t7
private theorem n9561_0_0j8 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t8
private theorem n9561_0_0j9 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9561_0_0v (by simp) n9561_0_0t9
private theorem n9561_0_0j4 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9561_valid endpointValue9562_valid endpointPass9561_4
private theorem n9561_0_0j10 : SpanFeatureComponent (atomOwner ⟨9561,by decide⟩) 135 (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9561_valid endpointValue9562_valid endpointPass9561_10
theorem atomReplay9561 : Numerics.SpanFeatureBounds (atomOwner ⟨9561,by decide⟩) (atomSpan ⟨9561,by decide⟩) (atomLeft ⟨9561,by decide⟩) (atomRight ⟨9561,by decide⟩) := by
  have hs : atomSpan ⟨9561,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9561,by decide⟩ = (⟨1139350973,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9561,by decide⟩ = (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9561_0_0j0
  · exact n9561_0_0j1
  · exact n9561_0_0j2
  · exact n9561_0_0j3
  · exact n9561_0_0j4
  · exact n9561_0_0j5
  · exact n9561_0_0j6
  · exact n9561_0_0j7
  · exact n9561_0_0j8
  · exact n9561_0_0j9
  · exact n9561_0_0j10
private theorem n9562_0_0j0 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t0
private theorem n9562_0_0j1 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t1
private theorem n9562_0_0j2 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t2
private theorem n9562_0_0j3 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t3
private theorem n9562_0_0j5 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t5
private theorem n9562_0_0j6 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9562_0_0v (fun _ => activeSpan135) n9562_0_0t6
private theorem n9562_0_0j7 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t7
private theorem n9562_0_0j8 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t8
private theorem n9562_0_0j9 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9562_0_0v (by simp) n9562_0_0t9
private theorem n9562_0_0j4 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9562_valid endpointValue9563_valid endpointPass9562_4
private theorem n9562_0_0j10 : SpanFeatureComponent (atomOwner ⟨9562,by decide⟩) 135 (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9562_valid endpointValue9563_valid endpointPass9562_10
theorem atomReplay9562 : Numerics.SpanFeatureBounds (atomOwner ⟨9562,by decide⟩) (atomSpan ⟨9562,by decide⟩) (atomLeft ⟨9562,by decide⟩) (atomRight ⟨9562,by decide⟩) := by
  have hs : atomSpan ⟨9562,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9562,by decide⟩ = (⟨769070603,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9562,by decide⟩ = (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9562_0_0j0
  · exact n9562_0_0j1
  · exact n9562_0_0j2
  · exact n9562_0_0j3
  · exact n9562_0_0j4
  · exact n9562_0_0j5
  · exact n9562_0_0j6
  · exact n9562_0_0j7
  · exact n9562_0_0j8
  · exact n9562_0_0j9
  · exact n9562_0_0j10
private theorem n9563_0_0j0 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t0
private theorem n9563_0_0j1 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t1
private theorem n9563_0_0j2 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t2
private theorem n9563_0_0j3 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t3
private theorem n9563_0_0j5 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t5
private theorem n9563_0_0j6 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9563_0_0v (fun _ => activeSpan135) n9563_0_0t6
private theorem n9563_0_0j7 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t7
private theorem n9563_0_0j8 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t8
private theorem n9563_0_0j9 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9563_0_0v (by simp) n9563_0_0t9
private theorem n9563_0_0j4 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9563_valid endpointValue9564_valid endpointPass9563_4
private theorem n9563_0_0j10 : SpanFeatureComponent (atomOwner ⟨9563,by decide⟩) 135 (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) (⟨17802961,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9563_valid endpointValue9564_valid endpointPass9563_10
theorem atomReplay9563 : Numerics.SpanFeatureBounds (atomOwner ⟨9563,by decide⟩) (atomSpan ⟨9563,by decide⟩) (atomLeft ⟨9563,by decide⟩) (atomRight ⟨9563,by decide⟩) := by
  have hs : atomSpan ⟨9563,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9563,by decide⟩ = (⟨30763170901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9563,by decide⟩ = (⟨17802961,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9563_0_0j0
  · exact n9563_0_0j1
  · exact n9563_0_0j2
  · exact n9563_0_0j3
  · exact n9563_0_0j4
  · exact n9563_0_0j5
  · exact n9563_0_0j6
  · exact n9563_0_0j7
  · exact n9563_0_0j8
  · exact n9563_0_0j9
  · exact n9563_0_0j10
private theorem n9564_0_0j0 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t0
private theorem n9564_0_0j1 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t1
private theorem n9564_0_0j2 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t2
private theorem n9564_0_0j3 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t3
private theorem n9564_0_0j5 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t5
private theorem n9564_0_0j6 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9564_0_0v (fun _ => activeSpan135) n9564_0_0t6
private theorem n9564_0_0j7 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t7
private theorem n9564_0_0j8 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t8
private theorem n9564_0_0j9 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9564_0_0v (by simp) n9564_0_0t9
private theorem n9564_0_0j4 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9564_valid endpointValue9565_valid endpointPass9564_4
private theorem n9564_0_0j10 : SpanFeatureComponent (atomOwner ⟨9564,by decide⟩) 135 (⟨17802961,26214400,by decide,by decide⟩ : ℚ) (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9564_valid endpointValue9565_valid endpointPass9564_10
theorem atomReplay9564 : Numerics.SpanFeatureBounds (atomOwner ⟨9564,by decide⟩) (atomSpan ⟨9564,by decide⟩) (atomLeft ⟨9564,by decide⟩) (atomRight ⟨9564,by decide⟩) := by
  have hs : atomSpan ⟨9564,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9564,by decide⟩ = (⟨17802961,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9564,by decide⟩ = (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9564_0_0j0
  · exact n9564_0_0j1
  · exact n9564_0_0j2
  · exact n9564_0_0j3
  · exact n9564_0_0j4
  · exact n9564_0_0j5
  · exact n9564_0_0j6
  · exact n9564_0_0j7
  · exact n9564_0_0j8
  · exact n9564_0_0j9
  · exact n9564_0_0j10
private theorem n9565_0_0j0 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t0
private theorem n9565_0_0j1 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t1
private theorem n9565_0_0j2 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t2
private theorem n9565_0_0j3 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t3
private theorem n9565_0_0j5 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t5
private theorem n9565_0_0j6 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9565_0_0v (fun _ => activeSpan135) n9565_0_0t6
private theorem n9565_0_0j7 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t7
private theorem n9565_0_0j8 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t8
private theorem n9565_0_0j9 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9565_0_0v (by simp) n9565_0_0t9
private theorem n9565_0_0j4 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9565_valid endpointValue9566_valid endpointPass9565_4
private theorem n9565_0_0j10 : SpanFeatureComponent (atomOwner ⟨9565,by decide⟩) 135 (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9565_valid endpointValue9566_valid endpointPass9565_10
theorem atomReplay9565 : Numerics.SpanFeatureBounds (atomOwner ⟨9565,by decide⟩) (atomSpan ⟨9565,by decide⟩) (atomLeft ⟨9565,by decide⟩) (atomRight ⟨9565,by decide⟩) := by
  have hs : atomSpan ⟨9565,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9565,by decide⟩ = (⟨6152772247,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9565,by decide⟩ = (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9565_0_0j0
  · exact n9565_0_0j1
  · exact n9565_0_0j2
  · exact n9565_0_0j3
  · exact n9565_0_0j4
  · exact n9565_0_0j5
  · exact n9565_0_0j6
  · exact n9565_0_0j7
  · exact n9565_0_0j8
  · exact n9565_0_0j9
  · exact n9565_0_0j10
private theorem n9566_0_0j0 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t0
private theorem n9566_0_0j1 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t1
private theorem n9566_0_0j2 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t2
private theorem n9566_0_0j3 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t3
private theorem n9566_0_0j5 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t5
private theorem n9566_0_0j6 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9566_0_0v (fun _ => activeSpan135) n9566_0_0t6
private theorem n9566_0_0j7 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t7
private theorem n9566_0_0j8 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t8
private theorem n9566_0_0j9 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9566_0_0v (by simp) n9566_0_0t9
private theorem n9566_0_0j4 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9566_valid endpointValue9567_valid endpointPass9566_4
private theorem n9566_0_0j10 : SpanFeatureComponent (atomOwner ⟨9566,by decide⟩) 135 (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) (⟨45577107,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9566_valid endpointValue9567_valid endpointPass9566_10
theorem atomReplay9566 : Numerics.SpanFeatureBounds (atomOwner ⟨9566,by decide⟩) (atomSpan ⟨9566,by decide⟩) (atomLeft ⟨9566,by decide⟩) (atomRight ⟨9566,by decide⟩) := by
  have hs : atomSpan ⟨9566,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9566,by decide⟩ = (⟨3845525597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9566,by decide⟩ = (⟨45577107,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9566_0_0j0
  · exact n9566_0_0j1
  · exact n9566_0_0j2
  · exact n9566_0_0j3
  · exact n9566_0_0j4
  · exact n9566_0_0j5
  · exact n9566_0_0j6
  · exact n9566_0_0j7
  · exact n9566_0_0j8
  · exact n9566_0_0j9
  · exact n9566_0_0j10
private theorem n9567_0_0j0 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t0
private theorem n9567_0_0j1 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t1
private theorem n9567_0_0j2 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t2
private theorem n9567_0_0j3 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t3
private theorem n9567_0_0j5 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t5
private theorem n9567_0_0j6 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9567_0_0v (fun _ => activeSpan135) n9567_0_0t6
private theorem n9567_0_0j7 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t7
private theorem n9567_0_0j8 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t8
private theorem n9567_0_0j9 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9567_0_0v (by simp) n9567_0_0t9
private theorem n9567_0_0j4 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9567_valid endpointValue9568_valid endpointPass9567_4
private theorem n9567_0_0j10 : SpanFeatureComponent (atomOwner ⟨9567,by decide⟩) 135 (⟨45577107,67108864,by decide,by decide⟩ : ℚ) (⟨60087673,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9567_valid endpointValue9568_valid endpointPass9567_10
theorem atomReplay9567 : Numerics.SpanFeatureBounds (atomOwner ⟨9567,by decide⟩) (atomSpan ⟨9567,by decide⟩) (atomLeft ⟨9567,by decide⟩) (atomRight ⟨9567,by decide⟩) := by
  have hs : atomSpan ⟨9567,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9567,by decide⟩ = (⟨45577107,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9567,by decide⟩ = (⟨60087673,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9567_0_0j0
  · exact n9567_0_0j1
  · exact n9567_0_0j2
  · exact n9567_0_0j3
  · exact n9567_0_0j4
  · exact n9567_0_0j5
  · exact n9567_0_0j6
  · exact n9567_0_0j7
  · exact n9567_0_0j8
  · exact n9567_0_0j9
  · exact n9567_0_0j10

theorem replayPart298 : CoversIndices AtomReplayed 9536 9568 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9536 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9536
  · intro h
    exact atomReplay9537
  · intro h
    exact atomReplay9538
  · intro h
    exact atomReplay9539
  · intro h
    exact atomReplay9540
  · intro h
    exact atomReplay9541
  · intro h
    exact atomReplay9542
  · intro h
    exact atomReplay9543
  · intro h
    exact atomReplay9544
  · intro h
    exact atomReplay9545
  · intro h
    exact atomReplay9546
  · intro h
    exact atomReplay9547
  · intro h
    exact atomReplay9548
  · intro h
    exact atomReplay9549
  · intro h
    exact atomReplay9550
  · intro h
    exact atomReplay9551
  · intro h
    exact atomReplay9552
  · intro h
    exact atomReplay9553
  · intro h
    exact atomReplay9554
  · intro h
    exact atomReplay9555
  · intro h
    exact atomReplay9556
  · intro h
    exact atomReplay9557
  · intro h
    exact atomReplay9558
  · intro h
    exact atomReplay9559
  · intro h
    exact atomReplay9560
  · intro h
    exact atomReplay9561
  · intro h
    exact atomReplay9562
  · intro h
    exact atomReplay9563
  · intro h
    exact atomReplay9564
  · intro h
    exact atomReplay9565
  · intro h
    exact atomReplay9566
  · intro h
    exact atomReplay9567
end Frankl.CertificateFeature
