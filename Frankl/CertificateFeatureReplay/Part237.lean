import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part237
import Frankl.CertificateFeatureReplay.Part235
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7584_0_0j0 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t0
private theorem n7584_0_0j1 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t1
private theorem n7584_0_0j2 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t2
private theorem n7584_0_0j3 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t3
private theorem n7584_0_0j5 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t5
private theorem n7584_0_0j6 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7584_0_0v (fun _ => activeSpan132) n7584_0_0t6
private theorem n7584_0_0j7 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t7
private theorem n7584_0_0j8 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t8
private theorem n7584_0_0j9 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7584_0_0v (by simp) n7584_0_0t9
private theorem n7584_0_0j4 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7584_valid endpointValue7585_valid endpointPass7584_4
private theorem n7584_0_0j10 : SpanFeatureComponent (atomOwner ⟨7584,by decide⟩) 132 (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7584_valid endpointValue7585_valid endpointPass7584_10
theorem atomReplay7584 : Numerics.SpanFeatureBounds (atomOwner ⟨7584,by decide⟩) (atomSpan ⟨7584,by decide⟩) (atomLeft ⟨7584,by decide⟩) (atomRight ⟨7584,by decide⟩) := by
  have hs : atomSpan ⟨7584,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7584,by decide⟩ = (⟨1109722589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7584,by decide⟩ = (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7584_0_0j0
  · exact n7584_0_0j1
  · exact n7584_0_0j2
  · exact n7584_0_0j3
  · exact n7584_0_0j4
  · exact n7584_0_0j5
  · exact n7584_0_0j6
  · exact n7584_0_0j7
  · exact n7584_0_0j8
  · exact n7584_0_0j9
  · exact n7584_0_0j10
private theorem n7585_0_0j0 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t0
private theorem n7585_0_0j1 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t1
private theorem n7585_0_0j2 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t2
private theorem n7585_0_0j3 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t3
private theorem n7585_0_0j5 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t5
private theorem n7585_0_0j6 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7585_0_0v (fun _ => activeSpan132) n7585_0_0t6
private theorem n7585_0_0j7 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t7
private theorem n7585_0_0j8 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t8
private theorem n7585_0_0j9 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7585_0_0v (by simp) n7585_0_0t9
private theorem n7585_0_0j4 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7585_valid endpointValue7586_valid endpointPass7585_4
private theorem n7585_0_0j10 : SpanFeatureComponent (atomOwner ⟨7585,by decide⟩) 132 (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7585_valid endpointValue7586_valid endpointPass7585_10
theorem atomReplay7585 : Numerics.SpanFeatureBounds (atomOwner ⟨7585,by decide⟩) (atomSpan ⟨7585,by decide⟩) (atomLeft ⟨7585,by decide⟩) (atomRight ⟨7585,by decide⟩) := by
  have hs : atomSpan ⟨7585,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7585,by decide⟩ = (⟨749072891,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7585,by decide⟩ = (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7585_0_0j0
  · exact n7585_0_0j1
  · exact n7585_0_0j2
  · exact n7585_0_0j3
  · exact n7585_0_0j4
  · exact n7585_0_0j5
  · exact n7585_0_0j6
  · exact n7585_0_0j7
  · exact n7585_0_0j8
  · exact n7585_0_0j9
  · exact n7585_0_0j10
private theorem n7586_0_0j0 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t0
private theorem n7586_0_0j1 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t1
private theorem n7586_0_0j2 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t2
private theorem n7586_0_0j3 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t3
private theorem n7586_0_0j5 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t5
private theorem n7586_0_0j6 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7586_0_0v (fun _ => activeSpan132) n7586_0_0t6
private theorem n7586_0_0j7 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t7
private theorem n7586_0_0j8 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t8
private theorem n7586_0_0j9 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7586_0_0v (by simp) n7586_0_0t9
private theorem n7586_0_0j4 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7586_valid endpointValue7587_valid endpointPass7586_4
private theorem n7586_0_0j10 : SpanFeatureComponent (atomOwner ⟨7586,by decide⟩) 132 (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) (⟨17340121,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7586_valid endpointValue7587_valid endpointPass7586_10
theorem atomReplay7586 : Numerics.SpanFeatureBounds (atomOwner ⟨7586,by decide⟩) (atomSpan ⟨7586,by decide⟩) (atomLeft ⟨7586,by decide⟩) (atomRight ⟨7586,by decide⟩) := by
  have hs : atomSpan ⟨7586,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7586,by decide⟩ = (⟨29963322037,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7586,by decide⟩ = (⟨17340121,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7586_0_0j0
  · exact n7586_0_0j1
  · exact n7586_0_0j2
  · exact n7586_0_0j3
  · exact n7586_0_0j4
  · exact n7586_0_0j5
  · exact n7586_0_0j6
  · exact n7586_0_0j7
  · exact n7586_0_0j8
  · exact n7586_0_0j9
  · exact n7586_0_0j10
private theorem n7587_0_0j0 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t0
private theorem n7587_0_0j1 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t1
private theorem n7587_0_0j2 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t2
private theorem n7587_0_0j3 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t3
private theorem n7587_0_0j5 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t5
private theorem n7587_0_0j6 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7587_0_0v (fun _ => activeSpan132) n7587_0_0t6
private theorem n7587_0_0j7 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t7
private theorem n7587_0_0j8 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t8
private theorem n7587_0_0j9 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7587_0_0v (by simp) n7587_0_0t9
private theorem n7587_0_0j4 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7587_valid endpointValue7588_valid endpointPass7587_4
private theorem n7587_0_0j10 : SpanFeatureComponent (atomOwner ⟨7587,by decide⟩) 132 (⟨17340121,26214400,by decide,by decide⟩ : ℚ) (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7587_valid endpointValue7588_valid endpointPass7587_10
theorem atomReplay7587 : Numerics.SpanFeatureBounds (atomOwner ⟨7587,by decide⟩) (atomSpan ⟨7587,by decide⟩) (atomLeft ⟨7587,by decide⟩) (atomRight ⟨7587,by decide⟩) := by
  have hs : atomSpan ⟨7587,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7587,by decide⟩ = (⟨17340121,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7587,by decide⟩ = (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7587_0_0j0
  · exact n7587_0_0j1
  · exact n7587_0_0j2
  · exact n7587_0_0j3
  · exact n7587_0_0j4
  · exact n7587_0_0j5
  · exact n7587_0_0j6
  · exact n7587_0_0j7
  · exact n7587_0_0j8
  · exact n7587_0_0j9
  · exact n7587_0_0j10
private theorem n7588_0_0j0 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t0
private theorem n7588_0_0j1 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t1
private theorem n7588_0_0j2 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t2
private theorem n7588_0_0j3 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t3
private theorem n7588_0_0j5 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t5
private theorem n7588_0_0j6 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7588_0_0v (fun _ => activeSpan132) n7588_0_0t6
private theorem n7588_0_0j7 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t7
private theorem n7588_0_0j8 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t8
private theorem n7588_0_0j9 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7588_0_0v (by simp) n7588_0_0t9
private theorem n7588_0_0j4 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7588_valid endpointValue7589_valid endpointPass7588_4
private theorem n7588_0_0j10 : SpanFeatureComponent (atomOwner ⟨7588,by decide⟩) 132 (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7588_valid endpointValue7589_valid endpointPass7588_10
theorem atomReplay7588 : Numerics.SpanFeatureBounds (atomOwner ⟨7588,by decide⟩) (atomSpan ⟨7588,by decide⟩) (atomLeft ⟨7588,by decide⟩) (atomRight ⟨7588,by decide⟩) := by
  have hs : atomSpan ⟨7588,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7588,by decide⟩ = (⟨29964136787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7588,by decide⟩ = (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7588_0_0j0
  · exact n7588_0_0j1
  · exact n7588_0_0j2
  · exact n7588_0_0j3
  · exact n7588_0_0j4
  · exact n7588_0_0j5
  · exact n7588_0_0j6
  · exact n7588_0_0j7
  · exact n7588_0_0j8
  · exact n7588_0_0j9
  · exact n7588_0_0j10
private theorem n7589_0_0j0 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t0
private theorem n7589_0_0j1 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t1
private theorem n7589_0_0j2 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t2
private theorem n7589_0_0j3 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t3
private theorem n7589_0_0j5 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t5
private theorem n7589_0_0j6 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7589_0_0v (fun _ => activeSpan132) n7589_0_0t6
private theorem n7589_0_0j7 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t7
private theorem n7589_0_0j8 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t8
private theorem n7589_0_0j9 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7589_0_0v (by simp) n7589_0_0t9
private theorem n7589_0_0j4 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7589_valid endpointValue7590_valid endpointPass7589_4
private theorem n7589_0_0j10 : SpanFeatureComponent (atomOwner ⟨7589,by decide⟩) 132 (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) (⟨221962623,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7589_valid endpointValue7590_valid endpointPass7589_10
theorem atomReplay7589 : Numerics.SpanFeatureBounds (atomOwner ⟨7589,by decide⟩) (atomSpan ⟨7589,by decide⟩) (atomLeft ⟨7589,by decide⟩) (atomRight ⟨7589,by decide⟩) := by
  have hs : atomSpan ⟨7589,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7589,by decide⟩ = (⟨3745568141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7589,by decide⟩ = (⟨221962623,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7589_0_0j0
  · exact n7589_0_0j1
  · exact n7589_0_0j2
  · exact n7589_0_0j3
  · exact n7589_0_0j4
  · exact n7589_0_0j5
  · exact n7589_0_0j6
  · exact n7589_0_0j7
  · exact n7589_0_0j8
  · exact n7589_0_0j9
  · exact n7589_0_0j10
private theorem n7590_0_0j0 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t0
private theorem n7590_0_0j1 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t1
private theorem n7590_0_0j2 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t2
private theorem n7590_0_0j3 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t3
private theorem n7590_0_0j5 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t5
private theorem n7590_0_0j6 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7590_0_0v (fun _ => activeSpan132) n7590_0_0t6
private theorem n7590_0_0j7 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t7
private theorem n7590_0_0j8 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t8
private theorem n7590_0_0j9 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7590_0_0v (by simp) n7590_0_0t9
private theorem n7590_0_0j4 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7590_valid endpointValue7591_valid endpointPass7590_4
private theorem n7590_0_0j10 : SpanFeatureComponent (atomOwner ⟨7590,by decide⟩) 132 (⟨221962623,335544320,by decide,by decide⟩ : ℚ) (⟨58526101,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7590_valid endpointValue7591_valid endpointPass7590_10
theorem atomReplay7590 : Numerics.SpanFeatureBounds (atomOwner ⟨7590,by decide⟩) (atomSpan ⟨7590,by decide⟩) (atomLeft ⟨7590,by decide⟩) (atomRight ⟨7590,by decide⟩) := by
  have hs : atomSpan ⟨7590,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7590,by decide⟩ = (⟨221962623,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7590,by decide⟩ = (⟨58526101,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7590_0_0j0
  · exact n7590_0_0j1
  · exact n7590_0_0j2
  · exact n7590_0_0j3
  · exact n7590_0_0j4
  · exact n7590_0_0j5
  · exact n7590_0_0j6
  · exact n7590_0_0j7
  · exact n7590_0_0j8
  · exact n7590_0_0j9
  · exact n7590_0_0j10
private theorem n7591_0_0j0 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t0
private theorem n7591_0_0j1 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t1
private theorem n7591_0_0j2 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t2
private theorem n7591_0_0j3 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t3
private theorem n7591_0_0j5 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t5
private theorem n7591_0_0j6 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7591_0_0v (fun _ => activeSpan132) n7591_0_0t6
private theorem n7591_0_0j7 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t7
private theorem n7591_0_0j8 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t8
private theorem n7591_0_0j9 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7591_0_0v (by simp) n7591_0_0t9
private theorem n7591_0_0j4 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7591_valid endpointValue7592_valid endpointPass7591_4
private theorem n7591_0_0j10 : SpanFeatureComponent (atomOwner ⟨7591,by decide⟩) 132 (⟨58526101,88473600,by decide,by decide⟩ : ℚ) (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7591_valid endpointValue7592_valid endpointPass7591_10
theorem atomReplay7591 : Numerics.SpanFeatureBounds (atomOwner ⟨7591,by decide⟩) (atomSpan ⟨7591,by decide⟩) (atomLeft ⟨7591,by decide⟩) (atomRight ⟨7591,by decide⟩) := by
  have hs : atomSpan ⟨7591,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7591,by decide⟩ = (⟨58526101,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7591,by decide⟩ = (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7591_0_0j0
  · exact n7591_0_0j1
  · exact n7591_0_0j2
  · exact n7591_0_0j3
  · exact n7591_0_0j4
  · exact n7591_0_0j5
  · exact n7591_0_0j6
  · exact n7591_0_0j7
  · exact n7591_0_0j8
  · exact n7591_0_0j9
  · exact n7591_0_0j10
private theorem n7592_0_0j0 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t0
private theorem n7592_0_0j1 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t1
private theorem n7592_0_0j2 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t2
private theorem n7592_0_0j3 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t3
private theorem n7592_0_0j5 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t5
private theorem n7592_0_0j6 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7592_0_0v (fun _ => activeSpan132) n7592_0_0t6
private theorem n7592_0_0j7 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t7
private theorem n7592_0_0j8 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t8
private theorem n7592_0_0j9 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7592_0_0v (by simp) n7592_0_0t9
private theorem n7592_0_0j4 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7592_valid endpointValue7593_valid endpointPass7592_4
private theorem n7592_0_0j10 : SpanFeatureComponent (atomOwner ⟨7592,by decide⟩) 132 (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) (⟨138732337,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7592_valid endpointValue7593_valid endpointPass7592_10
theorem atomReplay7592 : Numerics.SpanFeatureBounds (atomOwner ⟨7592,by decide⟩) (atomSpan ⟨7592,by decide⟩) (atomLeft ⟨7592,by decide⟩) (atomRight ⟨7592,by decide⟩) := by
  have hs : atomSpan ⟨7592,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7592,by decide⟩ = (⟨29965773943,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7592,by decide⟩ = (⟨138732337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7592_0_0j0
  · exact n7592_0_0j1
  · exact n7592_0_0j2
  · exact n7592_0_0j3
  · exact n7592_0_0j4
  · exact n7592_0_0j5
  · exact n7592_0_0j6
  · exact n7592_0_0j7
  · exact n7592_0_0j8
  · exact n7592_0_0j9
  · exact n7592_0_0j10
private theorem n7593_0_0j0 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t0
private theorem n7593_0_0j1 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t1
private theorem n7593_0_0j2 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t2
private theorem n7593_0_0j3 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t3
private theorem n7593_0_0j5 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t5
private theorem n7593_0_0j6 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7593_0_0v (fun _ => activeSpan132) n7593_0_0t6
private theorem n7593_0_0j7 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t7
private theorem n7593_0_0j8 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t8
private theorem n7593_0_0j9 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7593_0_0v (by simp) n7593_0_0t9
private theorem n7593_0_0j4 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7593_valid endpointValue7594_valid endpointPass7593_4
private theorem n7593_0_0j10 : SpanFeatureComponent (atomOwner ⟨7593,by decide⟩) 132 (⟨138732337,209715200,by decide,by decide⟩ : ℚ) (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7593_valid endpointValue7594_valid endpointPass7593_10
theorem atomReplay7593 : Numerics.SpanFeatureBounds (atomOwner ⟨7593,by decide⟩) (atomSpan ⟨7593,by decide⟩) (atomLeft ⟨7593,by decide⟩) (atomRight ⟨7593,by decide⟩) := by
  have hs : atomSpan ⟨7593,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7593,by decide⟩ = (⟨138732337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7593,by decide⟩ = (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7593_0_0j0
  · exact n7593_0_0j1
  · exact n7593_0_0j2
  · exact n7593_0_0j3
  · exact n7593_0_0j4
  · exact n7593_0_0j5
  · exact n7593_0_0j6
  · exact n7593_0_0j7
  · exact n7593_0_0j8
  · exact n7593_0_0j9
  · exact n7593_0_0j10
private theorem n7594_0_0j0 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t0
private theorem n7594_0_0j1 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t1
private theorem n7594_0_0j2 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t2
private theorem n7594_0_0j3 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t3
private theorem n7594_0_0j5 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t5
private theorem n7594_0_0j6 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7594_0_0v (fun _ => activeSpan132) n7594_0_0t6
private theorem n7594_0_0j7 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t7
private theorem n7594_0_0j8 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t8
private theorem n7594_0_0j9 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7594_0_0v (by simp) n7594_0_0t9
private theorem n7594_0_0j4 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7594_valid endpointValue7595_valid endpointPass7594_4
private theorem n7594_0_0j10 : SpanFeatureComponent (atomOwner ⟨7594,by decide⟩) 132 (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) (⟨93646901,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7594_valid endpointValue7595_valid endpointPass7594_10
theorem atomReplay7594 : Numerics.SpanFeatureBounds (atomOwner ⟨7594,by decide⟩) (atomSpan ⟨7594,by decide⟩) (atomLeft ⟨7594,by decide⟩) (atomRight ⟨7594,by decide⟩) := by
  have hs : atomSpan ⟨7594,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7594,by decide⟩ = (⟨29966596253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7594,by decide⟩ = (⟨93646901,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7594_0_0j0
  · exact n7594_0_0j1
  · exact n7594_0_0j2
  · exact n7594_0_0j3
  · exact n7594_0_0j4
  · exact n7594_0_0j5
  · exact n7594_0_0j6
  · exact n7594_0_0j7
  · exact n7594_0_0j8
  · exact n7594_0_0j9
  · exact n7594_0_0j10
private theorem n7595_0_0j0 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t0
private theorem n7595_0_0j1 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t1
private theorem n7595_0_0j2 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t2
private theorem n7595_0_0j3 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t3
private theorem n7595_0_0j5 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t5
private theorem n7595_0_0j6 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7595_0_0v (fun _ => activeSpan132) n7595_0_0t6
private theorem n7595_0_0j7 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t7
private theorem n7595_0_0j8 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t8
private theorem n7595_0_0j9 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7595_0_0v (by simp) n7595_0_0t9
private theorem n7595_0_0j4 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7595_valid endpointValue7596_valid endpointPass7595_4
private theorem n7595_0_0j10 : SpanFeatureComponent (atomOwner ⟨7595,by decide⟩) 132 (⟨93646901,141557760,by decide,by decide⟩ : ℚ) (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7595_valid endpointValue7596_valid endpointPass7595_10
theorem atomReplay7595 : Numerics.SpanFeatureBounds (atomOwner ⟨7595,by decide⟩) (atomSpan ⟨7595,by decide⟩) (atomLeft ⟨7595,by decide⟩) (atomRight ⟨7595,by decide⟩) := by
  have hs : atomSpan ⟨7595,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7595,by decide⟩ = (⟨93646901,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7595,by decide⟩ = (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7595_0_0j0
  · exact n7595_0_0j1
  · exact n7595_0_0j2
  · exact n7595_0_0j3
  · exact n7595_0_0j4
  · exact n7595_0_0j5
  · exact n7595_0_0j6
  · exact n7595_0_0j7
  · exact n7595_0_0j8
  · exact n7595_0_0j9
  · exact n7595_0_0j10
private theorem n7596_0_0j0 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t0
private theorem n7596_0_0j1 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t1
private theorem n7596_0_0j2 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t2
private theorem n7596_0_0j3 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t3
private theorem n7596_0_0j5 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t5
private theorem n7596_0_0j6 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7596_0_0v (fun _ => activeSpan132) n7596_0_0t6
private theorem n7596_0_0j7 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t7
private theorem n7596_0_0j8 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t8
private theorem n7596_0_0j9 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7596_0_0v (by simp) n7596_0_0t9
private theorem n7596_0_0j4 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7596_valid endpointValue7597_valid endpointPass7596_4
private theorem n7596_0_0j10 : SpanFeatureComponent (atomOwner ⟨7596,by decide⟩) 132 (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7596_valid endpointValue7597_valid endpointPass7596_10
theorem atomReplay7596 : Numerics.SpanFeatureBounds (atomOwner ⟨7596,by decide⟩) (atomSpan ⟨7596,by decide⟩) (atomLeft ⟨7596,by decide⟩) (atomRight ⟨7596,by decide⟩) := by
  have hs : atomSpan ⟨7596,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7596,by decide⟩ = (⟨1109904481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7596,by decide⟩ = (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7596_0_0j0
  · exact n7596_0_0j1
  · exact n7596_0_0j2
  · exact n7596_0_0j3
  · exact n7596_0_0j4
  · exact n7596_0_0j5
  · exact n7596_0_0j6
  · exact n7596_0_0j7
  · exact n7596_0_0j8
  · exact n7596_0_0j9
  · exact n7596_0_0j10
private theorem n7597_0_0j0 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t0
private theorem n7597_0_0j1 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t1
private theorem n7597_0_0j2 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t2
private theorem n7597_0_0j3 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t3
private theorem n7597_0_0j5 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t5
private theorem n7597_0_0j6 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7597_0_0v (fun _ => activeSpan132) n7597_0_0t6
private theorem n7597_0_0j7 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t7
private theorem n7597_0_0j8 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t8
private theorem n7597_0_0j9 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7597_0_0v (by simp) n7597_0_0t9
private theorem n7597_0_0j4 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7597_valid endpointValue7598_valid endpointPass7597_4
private theorem n7597_0_0j10 : SpanFeatureComponent (atomOwner ⟨7597,by decide⟩) 132 (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7597_valid endpointValue7598_valid endpointPass7597_10
theorem atomReplay7597 : Numerics.SpanFeatureBounds (atomOwner ⟨7597,by decide⟩) (atomSpan ⟨7597,by decide⟩) (atomLeft ⟨7597,by decide⟩) (atomRight ⟨7597,by decide⟩) := by
  have hs : atomSpan ⟨7597,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7597,by decide⟩ = (⟨3745979281,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7597,by decide⟩ = (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7597_0_0j0
  · exact n7597_0_0j1
  · exact n7597_0_0j2
  · exact n7597_0_0j3
  · exact n7597_0_0j4
  · exact n7597_0_0j5
  · exact n7597_0_0j6
  · exact n7597_0_0j7
  · exact n7597_0_0j8
  · exact n7597_0_0j9
  · exact n7597_0_0j10
private theorem n7598_0_0j0 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t0
private theorem n7598_0_0j1 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t1
private theorem n7598_0_0j2 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t2
private theorem n7598_0_0j3 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t3
private theorem n7598_0_0j5 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t5
private theorem n7598_0_0j6 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7598_0_0v (fun _ => activeSpan132) n7598_0_0t6
private theorem n7598_0_0j7 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t7
private theorem n7598_0_0j8 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t8
private theorem n7598_0_0j9 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7598_0_0v (by simp) n7598_0_0t9
private theorem n7598_0_0j4 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7598_valid endpointValue7599_valid endpointPass7598_4
private theorem n7598_0_0j10 : SpanFeatureComponent (atomOwner ⟨7598,by decide⟩) 132 (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) (⟨33873,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7598_valid endpointValue7599_valid endpointPass7598_10
theorem atomReplay7598 : Numerics.SpanFeatureBounds (atomOwner ⟨7598,by decide⟩) (atomSpan ⟨7598,by decide⟩) (atomLeft ⟨7598,by decide⟩) (atomRight ⟨7598,by decide⟩) := by
  have hs : atomSpan ⟨7598,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7598,by decide⟩ = (⟨29968248097,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7598,by decide⟩ = (⟨33873,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7598_0_0j0
  · exact n7598_0_0j1
  · exact n7598_0_0j2
  · exact n7598_0_0j3
  · exact n7598_0_0j4
  · exact n7598_0_0j5
  · exact n7598_0_0j6
  · exact n7598_0_0j7
  · exact n7598_0_0j8
  · exact n7598_0_0j9
  · exact n7598_0_0j10
private theorem n7599_0_0j0 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t0
private theorem n7599_0_0j1 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t1
private theorem n7599_0_0j2 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t2
private theorem n7599_0_0j3 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t3
private theorem n7599_0_0j5 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t5
private theorem n7599_0_0j6 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7599_0_0v (fun _ => activeSpan132) n7599_0_0t6
private theorem n7599_0_0j7 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t7
private theorem n7599_0_0j8 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t8
private theorem n7599_0_0j9 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7599_0_0v (by simp) n7599_0_0t9
private theorem n7599_0_0j4 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7599_valid endpointValue7600_valid endpointPass7599_4
private theorem n7599_0_0j10 : SpanFeatureComponent (atomOwner ⟨7599,by decide⟩) 132 (⟨33873,51200,by decide,by decide⟩ : ℚ) (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7599_valid endpointValue7600_valid endpointPass7599_10
theorem atomReplay7599 : Numerics.SpanFeatureBounds (atomOwner ⟨7599,by decide⟩) (atomSpan ⟨7599,by decide⟩) (atomLeft ⟨7599,by decide⟩) (atomRight ⟨7599,by decide⟩) := by
  have hs : atomSpan ⟨7599,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7599,by decide⟩ = (⟨33873,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7599,by decide⟩ = (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7599_0_0j0
  · exact n7599_0_0j1
  · exact n7599_0_0j2
  · exact n7599_0_0j3
  · exact n7599_0_0j4
  · exact n7599_0_0j5
  · exact n7599_0_0j6
  · exact n7599_0_0j7
  · exact n7599_0_0j8
  · exact n7599_0_0j9
  · exact n7599_0_0j10
private theorem n7600_0_0j0 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t0
private theorem n7600_0_0j1 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t1
private theorem n7600_0_0j2 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t2
private theorem n7600_0_0j3 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t3
private theorem n7600_0_0j5 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t5
private theorem n7600_0_0j6 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7600_0_0v (fun _ => activeSpan132) n7600_0_0t6
private theorem n7600_0_0j7 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t7
private theorem n7600_0_0j8 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t8
private theorem n7600_0_0j9 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7600_0_0v (by simp) n7600_0_0t9
private theorem n7600_0_0j4 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7600_valid endpointValue7601_valid endpointPass7600_4
private theorem n7600_0_0j10 : SpanFeatureComponent (atomOwner ⟨7600,by decide⟩) 132 (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7600_valid endpointValue7601_valid endpointPass7600_10
theorem atomReplay7600 : Numerics.SpanFeatureBounds (atomOwner ⟨7600,by decide⟩) (atomSpan ⟨7600,by decide⟩) (atomLeft ⟨7600,by decide⟩) (atomRight ⟨7600,by decide⟩) := by
  have hs : atomSpan ⟨7600,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7600,by decide⟩ = (⟨5993815507,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7600,by decide⟩ = (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7600_0_0j0
  · exact n7600_0_0j1
  · exact n7600_0_0j2
  · exact n7600_0_0j3
  · exact n7600_0_0j4
  · exact n7600_0_0j5
  · exact n7600_0_0j6
  · exact n7600_0_0j7
  · exact n7600_0_0j8
  · exact n7600_0_0j9
  · exact n7600_0_0j10
private theorem n7601_0_0j0 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t0
private theorem n7601_0_0j1 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t1
private theorem n7601_0_0j2 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t2
private theorem n7601_0_0j3 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t3
private theorem n7601_0_0j5 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t5
private theorem n7601_0_0j6 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7601_0_0v (fun _ => activeSpan132) n7601_0_0t6
private theorem n7601_0_0j7 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t7
private theorem n7601_0_0j8 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t8
private theorem n7601_0_0j9 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7601_0_0v (by simp) n7601_0_0t9
private theorem n7601_0_0j4 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7601_valid endpointValue7602_valid endpointPass7601_4
private theorem n7601_0_0j10 : SpanFeatureComponent (atomOwner ⟨7601,by decide⟩) 132 (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7601_valid endpointValue7602_valid endpointPass7601_10
theorem atomReplay7601 : Numerics.SpanFeatureBounds (atomOwner ⟨7601,by decide⟩) (atomSpan ⟨7601,by decide⟩) (atomLeft ⟨7601,by decide⟩) (atomRight ⟨7601,by decide⟩) := by
  have hs : atomSpan ⟨7601,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7601,by decide⟩ = (⟨3746186639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7601,by decide⟩ = (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7601_0_0j0
  · exact n7601_0_0j1
  · exact n7601_0_0j2
  · exact n7601_0_0j3
  · exact n7601_0_0j4
  · exact n7601_0_0j5
  · exact n7601_0_0j6
  · exact n7601_0_0j7
  · exact n7601_0_0j8
  · exact n7601_0_0j9
  · exact n7601_0_0j10
private theorem n7602_0_0j0 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t0
private theorem n7602_0_0j1 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t1
private theorem n7602_0_0j2 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t2
private theorem n7602_0_0j3 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t3
private theorem n7602_0_0j5 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t5
private theorem n7602_0_0j6 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7602_0_0v (fun _ => activeSpan132) n7602_0_0t6
private theorem n7602_0_0j7 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t7
private theorem n7602_0_0j8 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t8
private theorem n7602_0_0j9 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7602_0_0v (by simp) n7602_0_0t9
private theorem n7602_0_0j4 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7602_valid endpointValue7603_valid endpointPass7602_4
private theorem n7602_0_0j10 : SpanFeatureComponent (atomOwner ⟨7602,by decide⟩) 132 (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) (⟨468286343,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7602_valid endpointValue7603_valid endpointPass7602_10
theorem atomReplay7602 : Numerics.SpanFeatureBounds (atomOwner ⟨7602,by decide⟩) (atomSpan ⟨7602,by decide⟩) (atomLeft ⟨7602,by decide⟩) (atomRight ⟨7602,by decide⟩) := by
  have hs : atomSpan ⟨7602,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7602,by decide⟩ = (⟨1109996639,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7602,by decide⟩ = (⟨468286343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7602_0_0j0
  · exact n7602_0_0j1
  · exact n7602_0_0j2
  · exact n7602_0_0j3
  · exact n7602_0_0j4
  · exact n7602_0_0j5
  · exact n7602_0_0j6
  · exact n7602_0_0j7
  · exact n7602_0_0j8
  · exact n7602_0_0j9
  · exact n7602_0_0j10
private theorem n7603_0_0j0 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t0
private theorem n7603_0_0j1 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t1
private theorem n7603_0_0j2 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t2
private theorem n7603_0_0j3 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t3
private theorem n7603_0_0j5 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t5
private theorem n7603_0_0j6 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7603_0_0v (fun _ => activeSpan132) n7603_0_0t6
private theorem n7603_0_0j7 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t7
private theorem n7603_0_0j8 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t8
private theorem n7603_0_0j9 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7603_0_0v (by simp) n7603_0_0t9
private theorem n7603_0_0j4 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7603_valid endpointValue7604_valid endpointPass7603_4
private theorem n7603_0_0j10 : SpanFeatureComponent (atomOwner ⟨7603,by decide⟩) 132 (⟨468286343,707788800,by decide,by decide⟩ : ℚ) (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7603_valid endpointValue7604_valid endpointPass7603_10
theorem atomReplay7603 : Numerics.SpanFeatureBounds (atomOwner ⟨7603,by decide⟩) (atomSpan ⟨7603,by decide⟩) (atomLeft ⟨7603,by decide⟩) (atomRight ⟨7603,by decide⟩) := by
  have hs : atomSpan ⟨7603,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7603,by decide⟩ = (⟨468286343,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7603,by decide⟩ = (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7603_0_0j0
  · exact n7603_0_0j1
  · exact n7603_0_0j2
  · exact n7603_0_0j3
  · exact n7603_0_0j4
  · exact n7603_0_0j5
  · exact n7603_0_0j6
  · exact n7603_0_0j7
  · exact n7603_0_0j8
  · exact n7603_0_0j9
  · exact n7603_0_0j10
private theorem n7604_0_0j0 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t0
private theorem n7604_0_0j1 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t1
private theorem n7604_0_0j2 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t2
private theorem n7604_0_0j3 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t3
private theorem n7604_0_0j5 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t5
private theorem n7604_0_0j6 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7604_0_0v (fun _ => activeSpan132) n7604_0_0t6
private theorem n7604_0_0j7 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t7
private theorem n7604_0_0j8 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t8
private theorem n7604_0_0j9 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7604_0_0v (by simp) n7604_0_0t9
private theorem n7604_0_0j4 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7604_valid endpointValue7605_valid endpointPass7604_4
private theorem n7604_0_0j10 : SpanFeatureComponent (atomOwner ⟨7604,by decide⟩) 132 (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) (⟨5550215,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7604_valid endpointValue7605_valid endpointPass7604_10
theorem atomReplay7604 : Numerics.SpanFeatureBounds (atomOwner ⟨7604,by decide⟩) (atomSpan ⟨7604,by decide⟩) (atomLeft ⟨7604,by decide⟩) (atomRight ⟨7604,by decide⟩) := by
  have hs : atomSpan ⟨7604,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7604,by decide⟩ = (⟨29970743203,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7604,by decide⟩ = (⟨5550215,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7604_0_0j0
  · exact n7604_0_0j1
  · exact n7604_0_0j2
  · exact n7604_0_0j3
  · exact n7604_0_0j4
  · exact n7604_0_0j5
  · exact n7604_0_0j6
  · exact n7604_0_0j7
  · exact n7604_0_0j8
  · exact n7604_0_0j9
  · exact n7604_0_0j10
private theorem n7605_0_0j0 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t0
private theorem n7605_0_0j1 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t1
private theorem n7605_0_0j2 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t2
private theorem n7605_0_0j3 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t3
private theorem n7605_0_0j5 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t5
private theorem n7605_0_0j6 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7605_0_0v (fun _ => activeSpan132) n7605_0_0t6
private theorem n7605_0_0j7 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t7
private theorem n7605_0_0j8 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t8
private theorem n7605_0_0j9 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7605_0_0v (by simp) n7605_0_0t9
private theorem n7605_0_0j4 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7605_valid endpointValue7606_valid endpointPass7605_4
private theorem n7605_0_0j10 : SpanFeatureComponent (atomOwner ⟨7605,by decide⟩) 132 (⟨5550215,8388608,by decide,by decide⟩ : ℚ) (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7605_valid endpointValue7606_valid endpointPass7605_10
theorem atomReplay7605 : Numerics.SpanFeatureBounds (atomOwner ⟨7605,by decide⟩) (atomSpan ⟨7605,by decide⟩) (atomLeft ⟨7605,by decide⟩) (atomRight ⟨7605,by decide⟩) := by
  have hs : atomSpan ⟨7605,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7605,by decide⟩ = (⟨5550215,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7605,by decide⟩ = (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7605_0_0j0
  · exact n7605_0_0j1
  · exact n7605_0_0j2
  · exact n7605_0_0j3
  · exact n7605_0_0j4
  · exact n7605_0_0j5
  · exact n7605_0_0j6
  · exact n7605_0_0j7
  · exact n7605_0_0j8
  · exact n7605_0_0j9
  · exact n7605_0_0j10
private theorem n7606_0_0j0 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t0
private theorem n7606_0_0j1 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t1
private theorem n7606_0_0j2 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t2
private theorem n7606_0_0j3 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t3
private theorem n7606_0_0j5 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t5
private theorem n7606_0_0j6 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7606_0_0v (fun _ => activeSpan132) n7606_0_0t6
private theorem n7606_0_0j7 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t7
private theorem n7606_0_0j8 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t8
private theorem n7606_0_0j9 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7606_0_0v (by simp) n7606_0_0t9
private theorem n7606_0_0j4 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7606_valid endpointValue7607_valid endpointPass7606_4
private theorem n7606_0_0j10 : SpanFeatureComponent (atomOwner ⟨7606,by decide⟩) 132 (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) (⟨58539059,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7606_valid endpointValue7607_valid endpointPass7606_10
theorem atomReplay7606 : Numerics.SpanFeatureBounds (atomOwner ⟨7606,by decide⟩) (atomSpan ⟨7606,by decide⟩) (atomLeft ⟨7606,by decide⟩) (atomRight ⟨7606,by decide⟩) := by
  have hs : atomSpan ⟨7606,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7606,by decide⟩ = (⟨29971579337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7606,by decide⟩ = (⟨58539059,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7606_0_0j0
  · exact n7606_0_0j1
  · exact n7606_0_0j2
  · exact n7606_0_0j3
  · exact n7606_0_0j4
  · exact n7606_0_0j5
  · exact n7606_0_0j6
  · exact n7606_0_0j7
  · exact n7606_0_0j8
  · exact n7606_0_0j9
  · exact n7606_0_0j10
private theorem n7607_0_0j0 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t0
private theorem n7607_0_0j1 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t1
private theorem n7607_0_0j2 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t2
private theorem n7607_0_0j3 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t3
private theorem n7607_0_0j5 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t5
private theorem n7607_0_0j6 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7607_0_0v (fun _ => activeSpan132) n7607_0_0t6
private theorem n7607_0_0j7 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t7
private theorem n7607_0_0j8 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t8
private theorem n7607_0_0j9 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7607_0_0v (by simp) n7607_0_0t9
private theorem n7607_0_0j4 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7607_valid endpointValue7608_valid endpointPass7607_4
private theorem n7607_0_0j10 : SpanFeatureComponent (atomOwner ⟨7607,by decide⟩) 132 (⟨58539059,88473600,by decide,by decide⟩ : ℚ) (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7607_valid endpointValue7608_valid endpointPass7607_10
theorem atomReplay7607 : Numerics.SpanFeatureBounds (atomOwner ⟨7607,by decide⟩) (atomSpan ⟨7607,by decide⟩) (atomLeft ⟨7607,by decide⟩) (atomRight ⟨7607,by decide⟩) := by
  have hs : atomSpan ⟨7607,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7607,by decide⟩ = (⟨58539059,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7607,by decide⟩ = (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7607_0_0j0
  · exact n7607_0_0j1
  · exact n7607_0_0j2
  · exact n7607_0_0j3
  · exact n7607_0_0j4
  · exact n7607_0_0j5
  · exact n7607_0_0j6
  · exact n7607_0_0j7
  · exact n7607_0_0j8
  · exact n7607_0_0j9
  · exact n7607_0_0j10
private theorem n7608_0_0j0 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t0
private theorem n7608_0_0j1 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t1
private theorem n7608_0_0j2 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t2
private theorem n7608_0_0j3 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t3
private theorem n7608_0_0j5 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t5
private theorem n7608_0_0j6 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7608_0_0v (fun _ => activeSpan132) n7608_0_0t6
private theorem n7608_0_0j7 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t7
private theorem n7608_0_0j8 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t8
private theorem n7608_0_0j9 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7608_0_0v (by simp) n7608_0_0t9
private theorem n7608_0_0j4 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7608_valid endpointValue7609_valid endpointPass7608_4
private theorem n7608_0_0j10 : SpanFeatureComponent (atomOwner ⟨7608,by decide⟩) 132 (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7608_valid endpointValue7609_valid endpointPass7608_10
theorem atomReplay7608 : Numerics.SpanFeatureBounds (atomOwner ⟨7608,by decide⟩) (atomSpan ⟨7608,by decide⟩) (atomLeft ⟨7608,by decide⟩) (atomRight ⟨7608,by decide⟩) := by
  have hs : atomSpan ⟨7608,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7608,by decide⟩ = (⟨1110089541,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7608,by decide⟩ = (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7608_0_0j0
  · exact n7608_0_0j1
  · exact n7608_0_0j2
  · exact n7608_0_0j3
  · exact n7608_0_0j4
  · exact n7608_0_0j5
  · exact n7608_0_0j6
  · exact n7608_0_0j7
  · exact n7608_0_0j8
  · exact n7608_0_0j9
  · exact n7608_0_0j10
private theorem n7609_0_0j0 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t0
private theorem n7609_0_0j1 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t1
private theorem n7609_0_0j2 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t2
private theorem n7609_0_0j3 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t3
private theorem n7609_0_0j5 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t5
private theorem n7609_0_0j6 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7609_0_0v (fun _ => activeSpan132) n7609_0_0t6
private theorem n7609_0_0j7 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t7
private theorem n7609_0_0j8 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t8
private theorem n7609_0_0j9 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7609_0_0v (by simp) n7609_0_0t9
private theorem n7609_0_0j4 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7609_valid endpointValue7610_valid endpointPass7609_4
private theorem n7609_0_0j10 : SpanFeatureComponent (atomOwner ⟨7609,by decide⟩) 132 (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7609_valid endpointValue7610_valid endpointPass7609_10
theorem atomReplay7609 : Numerics.SpanFeatureBounds (atomOwner ⟨7609,by decide⟩) (atomSpan ⟨7609,by decide⟩) (atomLeft ⟨7609,by decide⟩) (atomRight ⟨7609,by decide⟩) := by
  have hs : atomSpan ⟨7609,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7609,by decide⟩ = (⟨3746604691,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7609,by decide⟩ = (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7609_0_0j0
  · exact n7609_0_0j1
  · exact n7609_0_0j2
  · exact n7609_0_0j3
  · exact n7609_0_0j4
  · exact n7609_0_0j5
  · exact n7609_0_0j6
  · exact n7609_0_0j7
  · exact n7609_0_0j8
  · exact n7609_0_0j9
  · exact n7609_0_0j10
private theorem n7610_0_0j0 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t0
private theorem n7610_0_0j1 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t1
private theorem n7610_0_0j2 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t2
private theorem n7610_0_0j3 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t3
private theorem n7610_0_0j5 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t5
private theorem n7610_0_0j6 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7610_0_0v (fun _ => activeSpan132) n7610_0_0t6
private theorem n7610_0_0j7 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t7
private theorem n7610_0_0j8 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t8
private theorem n7610_0_0j9 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7610_0_0v (by simp) n7610_0_0t9
private theorem n7610_0_0j4 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7610_valid endpointValue7611_valid endpointPass7610_4
private theorem n7610_0_0j10 : SpanFeatureComponent (atomOwner ⟨7610,by decide⟩) 132 (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) (⟨17345879,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7610_valid endpointValue7611_valid endpointPass7610_10
theorem atomReplay7610 : Numerics.SpanFeatureBounds (atomOwner ⟨7610,by decide⟩) (atomSpan ⟨7610,by decide⟩) (atomLeft ⟨7610,by decide⟩) (atomRight ⟨7610,by decide⟩) := by
  have hs : atomSpan ⟨7610,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7610,by decide⟩ = (⟨5994651593,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7610,by decide⟩ = (⟨17345879,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7610_0_0j0
  · exact n7610_0_0j1
  · exact n7610_0_0j2
  · exact n7610_0_0j3
  · exact n7610_0_0j4
  · exact n7610_0_0j5
  · exact n7610_0_0j6
  · exact n7610_0_0j7
  · exact n7610_0_0j8
  · exact n7610_0_0j9
  · exact n7610_0_0j10
private theorem n7611_0_0j0 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t0
private theorem n7611_0_0j1 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t1
private theorem n7611_0_0j2 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t2
private theorem n7611_0_0j3 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t3
private theorem n7611_0_0j5 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t5
private theorem n7611_0_0j6 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7611_0_0v (fun _ => activeSpan132) n7611_0_0t6
private theorem n7611_0_0j7 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t7
private theorem n7611_0_0j8 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t8
private theorem n7611_0_0j9 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7611_0_0v (by simp) n7611_0_0t9
private theorem n7611_0_0j4 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7611_valid endpointValue7612_valid endpointPass7611_4
private theorem n7611_0_0j10 : SpanFeatureComponent (atomOwner ⟨7611,by decide⟩) 132 (⟨17345879,26214400,by decide,by decide⟩ : ℚ) (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7611_valid endpointValue7612_valid endpointPass7611_10
theorem atomReplay7611 : Numerics.SpanFeatureBounds (atomOwner ⟨7611,by decide⟩) (atomSpan ⟨7611,by decide⟩) (atomLeft ⟨7611,by decide⟩) (atomRight ⟨7611,by decide⟩) := by
  have hs : atomSpan ⟨7611,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7611,by decide⟩ = (⟨17345879,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7611,by decide⟩ = (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7611_0_0j0
  · exact n7611_0_0j1
  · exact n7611_0_0j2
  · exact n7611_0_0j3
  · exact n7611_0_0j4
  · exact n7611_0_0j5
  · exact n7611_0_0j6
  · exact n7611_0_0j7
  · exact n7611_0_0j8
  · exact n7611_0_0j9
  · exact n7611_0_0j10
private theorem n7612_0_0j0 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t0
private theorem n7612_0_0j1 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t1
private theorem n7612_0_0j2 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t2
private theorem n7612_0_0j3 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t3
private theorem n7612_0_0j5 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t5
private theorem n7612_0_0j6 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7612_0_0v (fun _ => activeSpan132) n7612_0_0t6
private theorem n7612_0_0j7 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t7
private theorem n7612_0_0j8 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t8
private theorem n7612_0_0j9 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7612_0_0v (by simp) n7612_0_0t9
private theorem n7612_0_0j4 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7612_valid endpointValue7613_valid endpointPass7612_4
private theorem n7612_0_0j10 : SpanFeatureComponent (atomOwner ⟨7612,by decide⟩) 132 (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7612_valid endpointValue7613_valid endpointPass7612_10
theorem atomReplay7612 : Numerics.SpanFeatureBounds (atomOwner ⟨7612,by decide⟩) (atomSpan ⟨7612,by decide⟩) (atomLeft ⟨7612,by decide⟩) (atomRight ⟨7612,by decide⟩) := by
  have hs : atomSpan ⟨7612,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7612,by decide⟩ = (⟨29974100363,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7612,by decide⟩ = (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7612_0_0j0
  · exact n7612_0_0j1
  · exact n7612_0_0j2
  · exact n7612_0_0j3
  · exact n7612_0_0j4
  · exact n7612_0_0j5
  · exact n7612_0_0j6
  · exact n7612_0_0j7
  · exact n7612_0_0j8
  · exact n7612_0_0j9
  · exact n7612_0_0j10
private theorem n7613_0_0j0 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t0
private theorem n7613_0_0j1 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t1
private theorem n7613_0_0j2 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t2
private theorem n7613_0_0j3 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t3
private theorem n7613_0_0j5 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t5
private theorem n7613_0_0j6 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7613_0_0v (fun _ => activeSpan132) n7613_0_0t6
private theorem n7613_0_0j7 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t7
private theorem n7613_0_0j8 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t8
private theorem n7613_0_0j9 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7613_0_0v (by simp) n7613_0_0t9
private theorem n7613_0_0j4 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7613_valid endpointValue7614_valid endpointPass7613_4
private theorem n7613_0_0j10 : SpanFeatureComponent (atomOwner ⟨7613,by decide⟩) 132 (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7613_valid endpointValue7614_valid endpointPass7613_10
theorem atomReplay7613 : Numerics.SpanFeatureBounds (atomOwner ⟨7613,by decide⟩) (atomSpan ⟨7613,by decide⟩) (atomLeft ⟨7613,by decide⟩) (atomRight ⟨7613,by decide⟩) := by
  have hs : atomSpan ⟨7613,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7613,by decide⟩ = (⟨3746815289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7613,by decide⟩ = (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7613_0_0j0
  · exact n7613_0_0j1
  · exact n7613_0_0j2
  · exact n7613_0_0j3
  · exact n7613_0_0j4
  · exact n7613_0_0j5
  · exact n7613_0_0j6
  · exact n7613_0_0j7
  · exact n7613_0_0j8
  · exact n7613_0_0j9
  · exact n7613_0_0j10
private theorem n7614_0_0j0 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t0
private theorem n7614_0_0j1 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t1
private theorem n7614_0_0j2 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t2
private theorem n7614_0_0j3 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t3
private theorem n7614_0_0j5 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t5
private theorem n7614_0_0j6 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7614_0_0v (fun _ => activeSpan132) n7614_0_0t6
private theorem n7614_0_0j7 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t7
private theorem n7614_0_0j8 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t8
private theorem n7614_0_0j9 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7614_0_0v (by simp) n7614_0_0t9
private theorem n7614_0_0j4 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7614_valid endpointValue7615_valid endpointPass7614_4
private theorem n7614_0_0j10 : SpanFeatureComponent (atomOwner ⟨7614,by decide⟩) 132 (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) (⟨1463641,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7614_valid endpointValue7615_valid endpointPass7614_10
theorem atomReplay7614 : Numerics.SpanFeatureBounds (atomOwner ⟨7614,by decide⟩) (atomSpan ⟨7614,by decide⟩) (atomLeft ⟨7614,by decide⟩) (atomRight ⟨7614,by decide⟩) := by
  have hs : atomSpan ⟨7614,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7614,by decide⟩ = (⟨1110183139,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7614,by decide⟩ = (⟨1463641,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7614_0_0j0
  · exact n7614_0_0j1
  · exact n7614_0_0j2
  · exact n7614_0_0j3
  · exact n7614_0_0j4
  · exact n7614_0_0j5
  · exact n7614_0_0j6
  · exact n7614_0_0j7
  · exact n7614_0_0j8
  · exact n7614_0_0j9
  · exact n7614_0_0j10
private theorem n7615_0_0j0 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t0
private theorem n7615_0_0j1 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t1
private theorem n7615_0_0j2 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t2
private theorem n7615_0_0j3 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t3
private theorem n7615_0_0j5 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t5
private theorem n7615_0_0j6 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7615_0_0v (fun _ => activeSpan132) n7615_0_0t6
private theorem n7615_0_0j7 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t7
private theorem n7615_0_0j8 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t8
private theorem n7615_0_0j9 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7615_0_0v (by simp) n7615_0_0t9
private theorem n7615_0_0j4 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7615_valid endpointValue7616_valid endpointPass7615_4
private theorem n7615_0_0j10 : SpanFeatureComponent (atomOwner ⟨7615,by decide⟩) 132 (⟨1463641,2211840,by decide,by decide⟩ : ℚ) (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7615_valid endpointValue7616_valid endpointPass7615_10
theorem atomReplay7615 : Numerics.SpanFeatureBounds (atomOwner ⟨7615,by decide⟩) (atomSpan ⟨7615,by decide⟩) (atomLeft ⟨7615,by decide⟩) (atomRight ⟨7615,by decide⟩) := by
  have hs : atomSpan ⟨7615,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7615,by decide⟩ = (⟨1463641,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7615,by decide⟩ = (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7615_0_0j0
  · exact n7615_0_0j1
  · exact n7615_0_0j2
  · exact n7615_0_0j3
  · exact n7615_0_0j4
  · exact n7615_0_0j5
  · exact n7615_0_0j6
  · exact n7615_0_0j7
  · exact n7615_0_0j8
  · exact n7615_0_0j9
  · exact n7615_0_0j10

theorem replayPart237 : CoversIndices AtomReplayed 7584 7616 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7584 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7584
  · intro h
    exact atomReplay7585
  · intro h
    exact atomReplay7586
  · intro h
    exact atomReplay7587
  · intro h
    exact atomReplay7588
  · intro h
    exact atomReplay7589
  · intro h
    exact atomReplay7590
  · intro h
    exact atomReplay7591
  · intro h
    exact atomReplay7592
  · intro h
    exact atomReplay7593
  · intro h
    exact atomReplay7594
  · intro h
    exact atomReplay7595
  · intro h
    exact atomReplay7596
  · intro h
    exact atomReplay7597
  · intro h
    exact atomReplay7598
  · intro h
    exact atomReplay7599
  · intro h
    exact atomReplay7600
  · intro h
    exact atomReplay7601
  · intro h
    exact atomReplay7602
  · intro h
    exact atomReplay7603
  · intro h
    exact atomReplay7604
  · intro h
    exact atomReplay7605
  · intro h
    exact atomReplay7606
  · intro h
    exact atomReplay7607
  · intro h
    exact atomReplay7608
  · intro h
    exact atomReplay7609
  · intro h
    exact atomReplay7610
  · intro h
    exact atomReplay7611
  · intro h
    exact atomReplay7612
  · intro h
    exact atomReplay7613
  · intro h
    exact atomReplay7614
  · intro h
    exact atomReplay7615
end Frankl.CertificateFeature
