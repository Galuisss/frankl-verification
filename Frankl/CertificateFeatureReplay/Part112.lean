import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part112
import Frankl.CertificateFeatureReplay.Part110
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3584_0_0j0 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t0
private theorem n3584_0_0j1 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t1
private theorem n3584_0_0j2 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t2
private theorem n3584_0_0j3 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t3
private theorem n3584_0_0j5 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t5
private theorem n3584_0_0j6 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3584_0_0v (fun _ => activeSpan125) n3584_0_0t6
private theorem n3584_0_0j7 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t7
private theorem n3584_0_0j8 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t8
private theorem n3584_0_0j9 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3584_0_0v (by simp) n3584_0_0t9
private theorem n3584_0_0j4 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3584_valid endpointValue3585_valid endpointPass3584_4
private theorem n3584_0_0j10 : SpanFeatureComponent (atomOwner ⟨3584,by decide⟩) 125 (⟨132058123,209715200,by decide,by decide⟩ : ℚ) (⟨6964111,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3584_valid endpointValue3585_valid endpointPass3584_10
theorem atomReplay3584 : Numerics.SpanFeatureBounds (atomOwner ⟨3584,by decide⟩) (atomSpan ⟨3584,by decide⟩) (atomLeft ⟨3584,by decide⟩) (atomRight ⟨3584,by decide⟩) := by
  have hs : atomSpan ⟨3584,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3584,by decide⟩ = (⟨132058123,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3584,by decide⟩ = (⟨6964111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3584_0_0j0
  · exact n3584_0_0j1
  · exact n3584_0_0j2
  · exact n3584_0_0j3
  · exact n3584_0_0j4
  · exact n3584_0_0j5
  · exact n3584_0_0j6
  · exact n3584_0_0j7
  · exact n3584_0_0j8
  · exact n3584_0_0j9
  · exact n3584_0_0j10
private theorem n3585_0_0j0 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t0
private theorem n3585_0_0j1 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t1
private theorem n3585_0_0j2 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t2
private theorem n3585_0_0j3 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t3
private theorem n3585_0_0j5 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t5
private theorem n3585_0_0j6 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3585_0_0v (fun _ => activeSpan125) n3585_0_0t6
private theorem n3585_0_0j7 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t7
private theorem n3585_0_0j8 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t8
private theorem n3585_0_0j9 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3585_0_0v (by simp) n3585_0_0t9
private theorem n3585_0_0j4 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3585_valid endpointValue3586_valid endpointPass3585_4
private theorem n3585_0_0j10 : SpanFeatureComponent (atomOwner ⟨3585,by decide⟩) 125 (⟨6964111,11059200,by decide,by decide⟩ : ℚ) (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3585_valid endpointValue3586_valid endpointPass3585_10
theorem atomReplay3585 : Numerics.SpanFeatureBounds (atomOwner ⟨3585,by decide⟩) (atomSpan ⟨3585,by decide⟩) (atomLeft ⟨3585,by decide⟩) (atomRight ⟨3585,by decide⟩) := by
  have hs : atomSpan ⟨3585,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3585,by decide⟩ = (⟨6964111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3585,by decide⟩ = (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3585_0_0j0
  · exact n3585_0_0j1
  · exact n3585_0_0j2
  · exact n3585_0_0j3
  · exact n3585_0_0j4
  · exact n3585_0_0j5
  · exact n3585_0_0j6
  · exact n3585_0_0j7
  · exact n3585_0_0j8
  · exact n3585_0_0j9
  · exact n3585_0_0j10
private theorem n3586_0_0j0 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t0
private theorem n3586_0_0j1 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t1
private theorem n3586_0_0j2 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t2
private theorem n3586_0_0j3 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t3
private theorem n3586_0_0j5 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t5
private theorem n3586_0_0j6 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3586_0_0v (fun _ => activeSpan125) n3586_0_0t6
private theorem n3586_0_0j7 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t7
private theorem n3586_0_0j8 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t8
private theorem n3586_0_0j9 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3586_0_0v (by simp) n3586_0_0t9
private theorem n3586_0_0j4 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3586_valid endpointValue3587_valid endpointPass3586_4
private theorem n3586_0_0j10 : SpanFeatureComponent (atomOwner ⟨3586,by decide⟩) 125 (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) (⟨660321,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3586_valid endpointValue3587_valid endpointPass3586_10
theorem atomReplay3586 : Numerics.SpanFeatureBounds (atomOwner ⟨3586,by decide⟩) (atomSpan ⟨3586,by decide⟩) (atomLeft ⟨3586,by decide⟩) (atomRight ⟨3586,by decide⟩) := by
  have hs : atomSpan ⟨3586,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3586,by decide⟩ = (⟨3565679527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3586,by decide⟩ = (⟨660321,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3586_0_0j0
  · exact n3586_0_0j1
  · exact n3586_0_0j2
  · exact n3586_0_0j3
  · exact n3586_0_0j4
  · exact n3586_0_0j5
  · exact n3586_0_0j6
  · exact n3586_0_0j7
  · exact n3586_0_0j8
  · exact n3586_0_0j9
  · exact n3586_0_0j10
private theorem n3587_0_0j0 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t0
private theorem n3587_0_0j1 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t1
private theorem n3587_0_0j2 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t2
private theorem n3587_0_0j3 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t3
private theorem n3587_0_0j5 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t5
private theorem n3587_0_0j6 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3587_0_0v (fun _ => activeSpan125) n3587_0_0t6
private theorem n3587_0_0j7 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t7
private theorem n3587_0_0j8 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t8
private theorem n3587_0_0j9 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3587_0_0v (by simp) n3587_0_0t9
private theorem n3587_0_0j4 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3587_valid endpointValue3588_valid endpointPass3587_4
private theorem n3587_0_0j10 : SpanFeatureComponent (atomOwner ⟨3587,by decide⟩) 125 (⟨660321,1048576,by decide,by decide⟩ : ℚ) (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3587_valid endpointValue3588_valid endpointPass3587_10
theorem atomReplay3587 : Numerics.SpanFeatureBounds (atomOwner ⟨3587,by decide⟩) (atomSpan ⟨3587,by decide⟩) (atomLeft ⟨3587,by decide⟩) (atomRight ⟨3587,by decide⟩) := by
  have hs : atomSpan ⟨3587,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3587,by decide⟩ = (⟨660321,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3587,by decide⟩ = (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3587_0_0j0
  · exact n3587_0_0j1
  · exact n3587_0_0j2
  · exact n3587_0_0j3
  · exact n3587_0_0j4
  · exact n3587_0_0j5
  · exact n3587_0_0j6
  · exact n3587_0_0j7
  · exact n3587_0_0j8
  · exact n3587_0_0j9
  · exact n3587_0_0j10
private theorem n3588_0_0j0 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t0
private theorem n3588_0_0j1 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t1
private theorem n3588_0_0j2 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t2
private theorem n3588_0_0j3 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t3
private theorem n3588_0_0j5 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t5
private theorem n3588_0_0j6 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3588_0_0v (fun _ => activeSpan125) n3588_0_0t6
private theorem n3588_0_0j7 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t7
private theorem n3588_0_0j8 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t8
private theorem n3588_0_0j9 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3588_0_0v (by simp) n3588_0_0t9
private theorem n3588_0_0j4 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3588_valid endpointValue3589_valid endpointPass3588_4
private theorem n3588_0_0j10 : SpanFeatureComponent (atomOwner ⟨3588,by decide⟩) 125 (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) (⟨55716229,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3588_valid endpointValue3589_valid endpointPass3588_10
theorem atomReplay3588 : Numerics.SpanFeatureBounds (atomOwner ⟨3588,by decide⟩) (atomSpan ⟨3588,by decide⟩) (atomLeft ⟨3588,by decide⟩) (atomRight ⟨3588,by decide⟩) := by
  have hs : atomSpan ⟨3588,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3588,by decide⟩ = (⟨713157289,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3588,by decide⟩ = (⟨55716229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3588_0_0j0
  · exact n3588_0_0j1
  · exact n3588_0_0j2
  · exact n3588_0_0j3
  · exact n3588_0_0j4
  · exact n3588_0_0j5
  · exact n3588_0_0j6
  · exact n3588_0_0j7
  · exact n3588_0_0j8
  · exact n3588_0_0j9
  · exact n3588_0_0j10
private theorem n3589_0_0j0 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t0
private theorem n3589_0_0j1 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t1
private theorem n3589_0_0j2 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t2
private theorem n3589_0_0j3 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t3
private theorem n3589_0_0j5 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t5
private theorem n3589_0_0j6 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3589_0_0v (fun _ => activeSpan125) n3589_0_0t6
private theorem n3589_0_0j7 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t7
private theorem n3589_0_0j8 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t8
private theorem n3589_0_0j9 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3589_0_0v (by simp) n3589_0_0t9
private theorem n3589_0_0j4 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3589_valid endpointValue3590_valid endpointPass3589_4
private theorem n3589_0_0j10 : SpanFeatureComponent (atomOwner ⟨3589,by decide⟩) 125 (⟨55716229,88473600,by decide,by decide⟩ : ℚ) (⟨132070001,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3589_valid endpointValue3590_valid endpointPass3589_10
theorem atomReplay3589 : Numerics.SpanFeatureBounds (atomOwner ⟨3589,by decide⟩) (atomSpan ⟨3589,by decide⟩) (atomLeft ⟨3589,by decide⟩) (atomRight ⟨3589,by decide⟩) := by
  have hs : atomSpan ⟨3589,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3589,by decide⟩ = (⟨55716229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3589,by decide⟩ = (⟨132070001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3589_0_0j0
  · exact n3589_0_0j1
  · exact n3589_0_0j2
  · exact n3589_0_0j3
  · exact n3589_0_0j4
  · exact n3589_0_0j5
  · exact n3589_0_0j6
  · exact n3589_0_0j7
  · exact n3589_0_0j8
  · exact n3589_0_0j9
  · exact n3589_0_0j10
private theorem n3590_0_0j0 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t0
private theorem n3590_0_0j1 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t1
private theorem n3590_0_0j2 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t2
private theorem n3590_0_0j3 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t3
private theorem n3590_0_0j5 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t5
private theorem n3590_0_0j6 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3590_0_0v (fun _ => activeSpan125) n3590_0_0t6
private theorem n3590_0_0j7 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t7
private theorem n3590_0_0j8 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t8
private theorem n3590_0_0j9 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3590_0_0v (by simp) n3590_0_0t9
private theorem n3590_0_0j4 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3590_valid endpointValue3591_valid endpointPass3590_4
private theorem n3590_0_0j10 : SpanFeatureComponent (atomOwner ⟨3590,by decide⟩) 125 (⟨132070001,209715200,by decide,by decide⟩ : ℚ) (⟨445742569,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3590_valid endpointValue3591_valid endpointPass3590_10
theorem atomReplay3590 : Numerics.SpanFeatureBounds (atomOwner ⟨3590,by decide⟩) (atomSpan ⟨3590,by decide⟩) (atomLeft ⟨3590,by decide⟩) (atomRight ⟨3590,by decide⟩) := by
  have hs : atomSpan ⟨3590,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3590,by decide⟩ = (⟨132070001,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3590,by decide⟩ = (⟨445742569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3590_0_0j0
  · exact n3590_0_0j1
  · exact n3590_0_0j2
  · exact n3590_0_0j3
  · exact n3590_0_0j4
  · exact n3590_0_0j5
  · exact n3590_0_0j6
  · exact n3590_0_0j7
  · exact n3590_0_0j8
  · exact n3590_0_0j9
  · exact n3590_0_0j10
private theorem n3591_0_0j0 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t0
private theorem n3591_0_0j1 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t1
private theorem n3591_0_0j2 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t2
private theorem n3591_0_0j3 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t3
private theorem n3591_0_0j5 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t5
private theorem n3591_0_0j6 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3591_0_0v (fun _ => activeSpan125) n3591_0_0t6
private theorem n3591_0_0j7 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t7
private theorem n3591_0_0j8 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t8
private theorem n3591_0_0j9 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3591_0_0v (by simp) n3591_0_0t9
private theorem n3591_0_0j4 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3591_valid endpointValue3592_valid endpointPass3591_4
private theorem n3591_0_0j10 : SpanFeatureComponent (atomOwner ⟨3591,by decide⟩) 125 (⟨445742569,707788800,by decide,by decide⟩ : ℚ) (⟨142639609,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3591_valid endpointValue3592_valid endpointPass3591_10
theorem atomReplay3591 : Numerics.SpanFeatureBounds (atomOwner ⟨3591,by decide⟩) (atomSpan ⟨3591,by decide⟩) (atomLeft ⟨3591,by decide⟩) (atomRight ⟨3591,by decide⟩) := by
  have hs : atomSpan ⟨3591,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3591,by decide⟩ = (⟨445742569,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3591,by decide⟩ = (⟨142639609,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3591_0_0j0
  · exact n3591_0_0j1
  · exact n3591_0_0j2
  · exact n3591_0_0j3
  · exact n3591_0_0j4
  · exact n3591_0_0j5
  · exact n3591_0_0j6
  · exact n3591_0_0j7
  · exact n3591_0_0j8
  · exact n3591_0_0j9
  · exact n3591_0_0j10
private theorem n3592_0_0j0 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t0
private theorem n3592_0_0j1 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t1
private theorem n3592_0_0j2 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t2
private theorem n3592_0_0j3 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t3
private theorem n3592_0_0j5 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t5
private theorem n3592_0_0j6 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3592_0_0v (fun _ => activeSpan125) n3592_0_0t6
private theorem n3592_0_0j7 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t7
private theorem n3592_0_0j8 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t8
private theorem n3592_0_0j9 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3592_0_0v (by simp) n3592_0_0t9
private theorem n3592_0_0j4 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3592_valid endpointValue3593_valid endpointPass3592_4
private theorem n3592_0_0j10 : SpanFeatureComponent (atomOwner ⟨3592,by decide⟩) 125 (⟨142639609,226492416,by decide,by decide⟩ : ℚ) (⟨6449,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3592_valid endpointValue3593_valid endpointPass3592_10
theorem atomReplay3592 : Numerics.SpanFeatureBounds (atomOwner ⟨3592,by decide⟩) (atomSpan ⟨3592,by decide⟩) (atomLeft ⟨3592,by decide⟩) (atomRight ⟨3592,by decide⟩) := by
  have hs : atomSpan ⟨3592,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3592,by decide⟩ = (⟨142639609,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3592,by decide⟩ = (⟨6449,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3592_0_0j0
  · exact n3592_0_0j1
  · exact n3592_0_0j2
  · exact n3592_0_0j3
  · exact n3592_0_0j4
  · exact n3592_0_0j5
  · exact n3592_0_0j6
  · exact n3592_0_0j7
  · exact n3592_0_0j8
  · exact n3592_0_0j9
  · exact n3592_0_0j10
private theorem n3593_0_0j0 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t0
private theorem n3593_0_0j1 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t1
private theorem n3593_0_0j2 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t2
private theorem n3593_0_0j3 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t3
private theorem n3593_0_0j5 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t5
private theorem n3593_0_0j6 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3593_0_0v (fun _ => activeSpan125) n3593_0_0t6
private theorem n3593_0_0j7 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t7
private theorem n3593_0_0j8 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t8
private theorem n3593_0_0j9 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3593_0_0v (by simp) n3593_0_0t9
private theorem n3593_0_0j4 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3593_valid endpointValue3594_valid endpointPass3593_4
private theorem n3593_0_0j10 : SpanFeatureComponent (atomOwner ⟨3593,by decide⟩) 125 (⟨6449,10240,by decide,by decide⟩ : ℚ) (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3593_valid endpointValue3594_valid endpointPass3593_10
theorem atomReplay3593 : Numerics.SpanFeatureBounds (atomOwner ⟨3593,by decide⟩) (atomSpan ⟨3593,by decide⟩) (atomLeft ⟨3593,by decide⟩) (atomRight ⟨3593,by decide⟩) := by
  have hs : atomSpan ⟨3593,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3593,by decide⟩ = (⟨6449,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3593,by decide⟩ = (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3593_0_0j0
  · exact n3593_0_0j1
  · exact n3593_0_0j2
  · exact n3593_0_0j3
  · exact n3593_0_0j4
  · exact n3593_0_0j5
  · exact n3593_0_0j6
  · exact n3593_0_0j7
  · exact n3593_0_0j8
  · exact n3593_0_0j9
  · exact n3593_0_0j10
private theorem n3594_0_0j0 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t0
private theorem n3594_0_0j1 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t1
private theorem n3594_0_0j2 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t2
private theorem n3594_0_0j3 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t3
private theorem n3594_0_0j5 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t5
private theorem n3594_0_0j6 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3594_0_0v (fun _ => activeSpan125) n3594_0_0t6
private theorem n3594_0_0j7 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t7
private theorem n3594_0_0j8 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t8
private theorem n3594_0_0j9 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3594_0_0v (by simp) n3594_0_0t9
private theorem n3594_0_0j4 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3594_valid endpointValue3595_valid endpointPass3594_4
private theorem n3594_0_0j10 : SpanFeatureComponent (atomOwner ⟨3594,by decide⟩) 125 (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) (⟨445766759,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3594_valid endpointValue3595_valid endpointPass3594_10
theorem atomReplay3594 : Numerics.SpanFeatureBounds (atomOwner ⟨3594,by decide⟩) (atomSpan ⟨3594,by decide⟩) (atomLeft ⟨3594,by decide⟩) (atomRight ⟨3594,by decide⟩) := by
  have hs : atomSpan ⟨3594,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3594,by decide⟩ = (⟨3566086991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3594,by decide⟩ = (⟨445766759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3594_0_0j0
  · exact n3594_0_0j1
  · exact n3594_0_0j2
  · exact n3594_0_0j3
  · exact n3594_0_0j4
  · exact n3594_0_0j5
  · exact n3594_0_0j6
  · exact n3594_0_0j7
  · exact n3594_0_0j8
  · exact n3594_0_0j9
  · exact n3594_0_0j10
private theorem n3595_0_0j0 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t0
private theorem n3595_0_0j1 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t1
private theorem n3595_0_0j2 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t2
private theorem n3595_0_0j3 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t3
private theorem n3595_0_0j5 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t5
private theorem n3595_0_0j6 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3595_0_0v (fun _ => activeSpan125) n3595_0_0t6
private theorem n3595_0_0j7 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t7
private theorem n3595_0_0j8 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t8
private theorem n3595_0_0j9 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3595_0_0v (by simp) n3595_0_0t9
private theorem n3595_0_0j4 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3595_valid endpointValue3596_valid endpointPass3595_4
private theorem n3595_0_0j10 : SpanFeatureComponent (atomOwner ⟨3595,by decide⟩) 125 (⟨445766759,707788800,by decide,by decide⟩ : ℚ) (⟨132080751,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3595_valid endpointValue3596_valid endpointPass3595_10
theorem atomReplay3595 : Numerics.SpanFeatureBounds (atomOwner ⟨3595,by decide⟩) (atomSpan ⟨3595,by decide⟩) (atomLeft ⟨3595,by decide⟩) (atomRight ⟨3595,by decide⟩) := by
  have hs : atomSpan ⟨3595,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3595,by decide⟩ = (⟨445766759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3595,by decide⟩ = (⟨132080751,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3595_0_0j0
  · exact n3595_0_0j1
  · exact n3595_0_0j2
  · exact n3595_0_0j3
  · exact n3595_0_0j4
  · exact n3595_0_0j5
  · exact n3595_0_0j6
  · exact n3595_0_0j7
  · exact n3595_0_0j8
  · exact n3595_0_0j9
  · exact n3595_0_0j10
private theorem n3596_0_0j0 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t0
private theorem n3596_0_0j1 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t1
private theorem n3596_0_0j2 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t2
private theorem n3596_0_0j3 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t3
private theorem n3596_0_0j5 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t5
private theorem n3596_0_0j6 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3596_0_0v (fun _ => activeSpan125) n3596_0_0t6
private theorem n3596_0_0j7 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t7
private theorem n3596_0_0j8 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t8
private theorem n3596_0_0j9 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3596_0_0v (by simp) n3596_0_0t9
private theorem n3596_0_0j4 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3596_valid endpointValue3597_valid endpointPass3596_4
private theorem n3596_0_0j10 : SpanFeatureComponent (atomOwner ⟨3596,by decide⟩) 125 (⟨132080751,209715200,by decide,by decide⟩ : ℚ) (⟨2228891,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3596_valid endpointValue3597_valid endpointPass3596_10
theorem atomReplay3596 : Numerics.SpanFeatureBounds (atomOwner ⟨3596,by decide⟩) (atomSpan ⟨3596,by decide⟩) (atomLeft ⟨3596,by decide⟩) (atomRight ⟨3596,by decide⟩) := by
  have hs : atomSpan ⟨3596,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3596,by decide⟩ = (⟨132080751,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3596,by decide⟩ = (⟨2228891,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3596_0_0j0
  · exact n3596_0_0j1
  · exact n3596_0_0j2
  · exact n3596_0_0j3
  · exact n3596_0_0j4
  · exact n3596_0_0j5
  · exact n3596_0_0j6
  · exact n3596_0_0j7
  · exact n3596_0_0j8
  · exact n3596_0_0j9
  · exact n3596_0_0j10
private theorem n3597_0_0j0 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t0
private theorem n3597_0_0j1 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t1
private theorem n3597_0_0j2 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t2
private theorem n3597_0_0j3 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t3
private theorem n3597_0_0j5 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t5
private theorem n3597_0_0j6 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3597_0_0v (fun _ => activeSpan125) n3597_0_0t6
private theorem n3597_0_0j7 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t7
private theorem n3597_0_0j8 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t8
private theorem n3597_0_0j9 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3597_0_0v (by simp) n3597_0_0t9
private theorem n3597_0_0j4 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3597_valid endpointValue3598_valid endpointPass3597_4
private theorem n3597_0_0j10 : SpanFeatureComponent (atomOwner ⟨3597,by decide⟩) 125 (⟨2228891,3538944,by decide,by decide⟩ : ℚ) (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3597_valid endpointValue3598_valid endpointPass3597_10
theorem atomReplay3597 : Numerics.SpanFeatureBounds (atomOwner ⟨3597,by decide⟩) (atomSpan ⟨3597,by decide⟩) (atomLeft ⟨3597,by decide⟩) (atomRight ⟨3597,by decide⟩) := by
  have hs : atomSpan ⟨3597,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3597,by decide⟩ = (⟨2228891,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3597,by decide⟩ = (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3597_0_0j0
  · exact n3597_0_0j1
  · exact n3597_0_0j2
  · exact n3597_0_0j3
  · exact n3597_0_0j4
  · exact n3597_0_0j5
  · exact n3597_0_0j6
  · exact n3597_0_0j7
  · exact n3597_0_0j8
  · exact n3597_0_0j9
  · exact n3597_0_0j10
private theorem n3598_0_0j0 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t0
private theorem n3598_0_0j1 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t1
private theorem n3598_0_0j2 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t2
private theorem n3598_0_0j3 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t3
private theorem n3598_0_0j5 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t5
private theorem n3598_0_0j6 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3598_0_0v (fun _ => activeSpan125) n3598_0_0t6
private theorem n3598_0_0j7 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t7
private theorem n3598_0_0j8 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t8
private theorem n3598_0_0j9 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3598_0_0v (by simp) n3598_0_0t9
private theorem n3598_0_0j4 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3598_valid endpointValue3599_valid endpointPass3598_4
private theorem n3598_0_0j10 : SpanFeatureComponent (atomOwner ⟨3598,by decide⟩) 125 (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) (⟨16510711,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3598_valid endpointValue3599_valid endpointPass3598_10
theorem atomReplay3598 : Numerics.SpanFeatureBounds (atomOwner ⟨3598,by decide⟩) (atomSpan ⟨3598,by decide⟩) (atomLeft ⟨3598,by decide⟩) (atomRight ⟨3598,by decide⟩) := by
  have hs : atomSpan ⟨3598,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3598,by decide⟩ = (⟨713254007,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3598,by decide⟩ = (⟨16510711,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3598_0_0j0
  · exact n3598_0_0j1
  · exact n3598_0_0j2
  · exact n3598_0_0j3
  · exact n3598_0_0j4
  · exact n3598_0_0j5
  · exact n3598_0_0j6
  · exact n3598_0_0j7
  · exact n3598_0_0j8
  · exact n3598_0_0j9
  · exact n3598_0_0j10
private theorem n3599_0_0j0 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t0
private theorem n3599_0_0j1 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t1
private theorem n3599_0_0j2 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t2
private theorem n3599_0_0j3 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t3
private theorem n3599_0_0j5 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t5
private theorem n3599_0_0j6 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3599_0_0v (fun _ => activeSpan125) n3599_0_0t6
private theorem n3599_0_0j7 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t7
private theorem n3599_0_0j8 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t8
private theorem n3599_0_0j9 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3599_0_0v (by simp) n3599_0_0t9
private theorem n3599_0_0j4 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3599_valid endpointValue3600_valid endpointPass3599_4
private theorem n3599_0_0j10 : SpanFeatureComponent (atomOwner ⟨3599,by decide⟩) 125 (⟨16510711,26214400,by decide,by decide⟩ : ℚ) (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3599_valid endpointValue3600_valid endpointPass3599_10
theorem atomReplay3599 : Numerics.SpanFeatureBounds (atomOwner ⟨3599,by decide⟩) (atomSpan ⟨3599,by decide⟩) (atomLeft ⟨3599,by decide⟩) (atomRight ⟨3599,by decide⟩) := by
  have hs : atomSpan ⟨3599,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3599,by decide⟩ = (⟨16510711,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3599,by decide⟩ = (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3599_0_0j0
  · exact n3599_0_0j1
  · exact n3599_0_0j2
  · exact n3599_0_0j3
  · exact n3599_0_0j4
  · exact n3599_0_0j5
  · exact n3599_0_0j6
  · exact n3599_0_0j7
  · exact n3599_0_0j8
  · exact n3599_0_0j9
  · exact n3599_0_0j10
private theorem n3600_0_0j0 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t0
private theorem n3600_0_0j1 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t1
private theorem n3600_0_0j2 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t2
private theorem n3600_0_0j3 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t3
private theorem n3600_0_0j5 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t5
private theorem n3600_0_0j6 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3600_0_0v (fun _ => activeSpan125) n3600_0_0t6
private theorem n3600_0_0j7 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t7
private theorem n3600_0_0j8 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t8
private theorem n3600_0_0j9 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3600_0_0v (by simp) n3600_0_0t9
private theorem n3600_0_0j4 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3600_valid endpointValue3601_valid endpointPass3600_4
private theorem n3600_0_0j10 : SpanFeatureComponent (atomOwner ⟨3600,by decide⟩) 125 (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) (⟨6965621,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3600_valid endpointValue3601_valid endpointPass3600_10
theorem atomReplay3600 : Numerics.SpanFeatureBounds (atomOwner ⟨3600,by decide⟩) (atomSpan ⟨3600,by decide⟩) (atomLeft ⟨3600,by decide⟩) (atomRight ⟨3600,by decide⟩) := by
  have hs : atomSpan ⟨3600,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3600,by decide⟩ = (⟨3566356217,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3600,by decide⟩ = (⟨6965621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3600_0_0j0
  · exact n3600_0_0j1
  · exact n3600_0_0j2
  · exact n3600_0_0j3
  · exact n3600_0_0j4
  · exact n3600_0_0j5
  · exact n3600_0_0j6
  · exact n3600_0_0j7
  · exact n3600_0_0j8
  · exact n3600_0_0j9
  · exact n3600_0_0j10
private theorem n3601_0_0j0 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t0
private theorem n3601_0_0j1 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t1
private theorem n3601_0_0j2 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t2
private theorem n3601_0_0j3 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t3
private theorem n3601_0_0j5 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t5
private theorem n3601_0_0j6 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3601_0_0v (fun _ => activeSpan125) n3601_0_0t6
private theorem n3601_0_0j7 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t7
private theorem n3601_0_0j8 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t8
private theorem n3601_0_0j9 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3601_0_0v (by simp) n3601_0_0t9
private theorem n3601_0_0j4 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3601_valid endpointValue3602_valid endpointPass3601_4
private theorem n3601_0_0j10 : SpanFeatureComponent (atomOwner ⟨3601,by decide⟩) 125 (⟨6965621,11059200,by decide,by decide⟩ : ℚ) (⟨5283613,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3601_valid endpointValue3602_valid endpointPass3601_10
theorem atomReplay3601 : Numerics.SpanFeatureBounds (atomOwner ⟨3601,by decide⟩) (atomSpan ⟨3601,by decide⟩) (atomLeft ⟨3601,by decide⟩) (atomRight ⟨3601,by decide⟩) := by
  have hs : atomSpan ⟨3601,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3601,by decide⟩ = (⟨6965621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3601,by decide⟩ = (⟨5283613,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3601_0_0j0
  · exact n3601_0_0j1
  · exact n3601_0_0j2
  · exact n3601_0_0j3
  · exact n3601_0_0j4
  · exact n3601_0_0j5
  · exact n3601_0_0j6
  · exact n3601_0_0j7
  · exact n3601_0_0j8
  · exact n3601_0_0j9
  · exact n3601_0_0j10
private theorem n3602_0_0j0 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t0
private theorem n3602_0_0j1 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t1
private theorem n3602_0_0j2 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t2
private theorem n3602_0_0j3 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t3
private theorem n3602_0_0j5 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t5
private theorem n3602_0_0j6 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3602_0_0v (fun _ => activeSpan125) n3602_0_0t6
private theorem n3602_0_0j7 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t7
private theorem n3602_0_0j8 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t8
private theorem n3602_0_0j9 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3602_0_0v (by simp) n3602_0_0t9
private theorem n3602_0_0j4 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3602_valid endpointValue3603_valid endpointPass3602_4
private theorem n3602_0_0j10 : SpanFeatureComponent (atomOwner ⟨3602,by decide⟩) 125 (⟨5283613,8388608,by decide,by decide⟩ : ℚ) (⟨89161967,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3602_valid endpointValue3603_valid endpointPass3602_10
theorem atomReplay3602 : Numerics.SpanFeatureBounds (atomOwner ⟨3602,by decide⟩) (atomSpan ⟨3602,by decide⟩) (atomLeft ⟨3602,by decide⟩) (atomRight ⟨3602,by decide⟩) := by
  have hs : atomSpan ⟨3602,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3602,by decide⟩ = (⟨5283613,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3602,by decide⟩ = (⟨89161967,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3602_0_0j0
  · exact n3602_0_0j1
  · exact n3602_0_0j2
  · exact n3602_0_0j3
  · exact n3602_0_0j4
  · exact n3602_0_0j5
  · exact n3602_0_0j6
  · exact n3602_0_0j7
  · exact n3602_0_0j8
  · exact n3602_0_0j9
  · exact n3602_0_0j10
private theorem n3603_0_0j0 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t0
private theorem n3603_0_0j1 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t1
private theorem n3603_0_0j2 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t2
private theorem n3603_0_0j3 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t3
private theorem n3603_0_0j5 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t5
private theorem n3603_0_0j6 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3603_0_0v (fun _ => activeSpan125) n3603_0_0t6
private theorem n3603_0_0j7 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t7
private theorem n3603_0_0j8 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t8
private theorem n3603_0_0j9 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3603_0_0v (by simp) n3603_0_0t9
private theorem n3603_0_0j4 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3603_valid endpointValue3604_valid endpointPass3603_4
private theorem n3603_0_0j10 : SpanFeatureComponent (atomOwner ⟨3603,by decide⟩) 125 (⟨89161967,141557760,by decide,by decide⟩ : ℚ) (⟨2063979,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3603_valid endpointValue3604_valid endpointPass3603_10
theorem atomReplay3603 : Numerics.SpanFeatureBounds (atomOwner ⟨3603,by decide⟩) (atomSpan ⟨3603,by decide⟩) (atomLeft ⟨3603,by decide⟩) (atomRight ⟨3603,by decide⟩) := by
  have hs : atomSpan ⟨3603,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3603,by decide⟩ = (⟨89161967,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3603,by decide⟩ = (⟨2063979,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3603_0_0j0
  · exact n3603_0_0j1
  · exact n3603_0_0j2
  · exact n3603_0_0j3
  · exact n3603_0_0j4
  · exact n3603_0_0j5
  · exact n3603_0_0j6
  · exact n3603_0_0j7
  · exact n3603_0_0j8
  · exact n3603_0_0j9
  · exact n3603_0_0j10
private theorem n3604_0_0j0 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t0
private theorem n3604_0_0j1 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t1
private theorem n3604_0_0j2 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t2
private theorem n3604_0_0j3 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t3
private theorem n3604_0_0j5 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t5
private theorem n3604_0_0j6 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3604_0_0v (fun _ => activeSpan125) n3604_0_0t6
private theorem n3604_0_0j7 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t7
private theorem n3604_0_0j8 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t8
private theorem n3604_0_0j9 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3604_0_0v (by simp) n3604_0_0t9
private theorem n3604_0_0j4 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3604_valid endpointValue3605_valid endpointPass3604_4
private theorem n3604_0_0j10 : SpanFeatureComponent (atomOwner ⟨3604,by decide⟩) 125 (⟨2063979,3276800,by decide,by decide⟩ : ℚ) (⟨17833145,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3604_valid endpointValue3605_valid endpointPass3604_10
theorem atomReplay3604 : Numerics.SpanFeatureBounds (atomOwner ⟨3604,by decide⟩) (atomSpan ⟨3604,by decide⟩) (atomLeft ⟨3604,by decide⟩) (atomRight ⟨3604,by decide⟩) := by
  have hs : atomSpan ⟨3604,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3604,by decide⟩ = (⟨2063979,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3604,by decide⟩ = (⟨17833145,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3604_0_0j0
  · exact n3604_0_0j1
  · exact n3604_0_0j2
  · exact n3604_0_0j3
  · exact n3604_0_0j4
  · exact n3604_0_0j5
  · exact n3604_0_0j6
  · exact n3604_0_0j7
  · exact n3604_0_0j8
  · exact n3604_0_0j9
  · exact n3604_0_0j10
private theorem n3605_0_0j0 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t0
private theorem n3605_0_0j1 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t1
private theorem n3605_0_0j2 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t2
private theorem n3605_0_0j3 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t3
private theorem n3605_0_0j5 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t5
private theorem n3605_0_0j6 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3605_0_0v (fun _ => activeSpan125) n3605_0_0t6
private theorem n3605_0_0j7 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t7
private theorem n3605_0_0j8 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t8
private theorem n3605_0_0j9 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3605_0_0v (by simp) n3605_0_0t9
private theorem n3605_0_0j4 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3605_valid endpointValue3606_valid endpointPass3605_4
private theorem n3605_0_0j10 : SpanFeatureComponent (atomOwner ⟨3605,by decide⟩) 125 (⟨17833145,28311552,by decide,by decide⟩ : ℚ) (⟨108847,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3605_valid endpointValue3606_valid endpointPass3605_10
theorem atomReplay3605 : Numerics.SpanFeatureBounds (atomOwner ⟨3605,by decide⟩) (atomSpan ⟨3605,by decide⟩) (atomLeft ⟨3605,by decide⟩) (atomRight ⟨3605,by decide⟩) := by
  have hs : atomSpan ⟨3605,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3605,by decide⟩ = (⟨17833145,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3605,by decide⟩ = (⟨108847,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3605_0_0j0
  · exact n3605_0_0j1
  · exact n3605_0_0j2
  · exact n3605_0_0j3
  · exact n3605_0_0j4
  · exact n3605_0_0j5
  · exact n3605_0_0j6
  · exact n3605_0_0j7
  · exact n3605_0_0j8
  · exact n3605_0_0j9
  · exact n3605_0_0j10
private theorem n3606_0_0j0 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t0
private theorem n3606_0_0j1 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t1
private theorem n3606_0_0j2 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t2
private theorem n3606_0_0j3 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t3
private theorem n3606_0_0j5 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t5
private theorem n3606_0_0j6 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3606_0_0v (fun _ => activeSpan125) n3606_0_0t6
private theorem n3606_0_0j7 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t7
private theorem n3606_0_0j8 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t8
private theorem n3606_0_0j9 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3606_0_0v (by simp) n3606_0_0t9
private theorem n3606_0_0j4 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3606_valid endpointValue3607_valid endpointPass3606_4
private theorem n3606_0_0j10 : SpanFeatureComponent (atomOwner ⟨3606,by decide⟩) 125 (⟨108847,172800,by decide,by decide⟩ : ℚ) (⟨16512797,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3606_valid endpointValue3607_valid endpointPass3606_10
theorem atomReplay3606 : Numerics.SpanFeatureBounds (atomOwner ⟨3606,by decide⟩) (atomSpan ⟨3606,by decide⟩) (atomLeft ⟨3606,by decide⟩) (atomRight ⟨3606,by decide⟩) := by
  have hs : atomSpan ⟨3606,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3606,by decide⟩ = (⟨108847,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3606,by decide⟩ = (⟨16512797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3606_0_0j0
  · exact n3606_0_0j1
  · exact n3606_0_0j2
  · exact n3606_0_0j3
  · exact n3606_0_0j4
  · exact n3606_0_0j5
  · exact n3606_0_0j6
  · exact n3606_0_0j7
  · exact n3606_0_0j8
  · exact n3606_0_0j9
  · exact n3606_0_0j10
private theorem n3607_0_0j0 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t0
private theorem n3607_0_0j1 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t1
private theorem n3607_0_0j2 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t2
private theorem n3607_0_0j3 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t3
private theorem n3607_0_0j5 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t5
private theorem n3607_0_0j6 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3607_0_0v (fun _ => activeSpan125) n3607_0_0t6
private theorem n3607_0_0j7 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t7
private theorem n3607_0_0j8 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t8
private theorem n3607_0_0j9 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3607_0_0v (by simp) n3607_0_0t9
private theorem n3607_0_0j4 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3607_valid endpointValue3608_valid endpointPass3607_4
private theorem n3607_0_0j10 : SpanFeatureComponent (atomOwner ⟨3607,by decide⟩) 125 (⟨16512797,26214400,by decide,by decide⟩ : ℚ) (⟨11146331,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3607_valid endpointValue3608_valid endpointPass3607_10
theorem atomReplay3607 : Numerics.SpanFeatureBounds (atomOwner ⟨3607,by decide⟩) (atomSpan ⟨3607,by decide⟩) (atomLeft ⟨3607,by decide⟩) (atomRight ⟨3607,by decide⟩) := by
  have hs : atomSpan ⟨3607,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3607,by decide⟩ = (⟨16512797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3607,by decide⟩ = (⟨11146331,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3607_0_0j0
  · exact n3607_0_0j1
  · exact n3607_0_0j2
  · exact n3607_0_0j3
  · exact n3607_0_0j4
  · exact n3607_0_0j5
  · exact n3607_0_0j6
  · exact n3607_0_0j7
  · exact n3607_0_0j8
  · exact n3607_0_0j9
  · exact n3607_0_0j10
private theorem n3608_0_0j0 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t0
private theorem n3608_0_0j1 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t1
private theorem n3608_0_0j2 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t2
private theorem n3608_0_0j3 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t3
private theorem n3608_0_0j5 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t5
private theorem n3608_0_0j6 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3608_0_0v (fun _ => activeSpan125) n3608_0_0t6
private theorem n3608_0_0j7 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t7
private theorem n3608_0_0j8 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t8
private theorem n3608_0_0j9 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3608_0_0v (by simp) n3608_0_0t9
private theorem n3608_0_0j4 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3608_valid endpointValue3609_valid endpointPass3608_4
private theorem n3608_0_0j10 : SpanFeatureComponent (atomOwner ⟨3608,by decide⟩) 125 (⟨11146331,17694720,by decide,by decide⟩ : ℚ) (⟨445860469,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3608_valid endpointValue3609_valid endpointPass3608_10
theorem atomReplay3608 : Numerics.SpanFeatureBounds (atomOwner ⟨3608,by decide⟩) (atomSpan ⟨3608,by decide⟩) (atomLeft ⟨3608,by decide⟩) (atomRight ⟨3608,by decide⟩) := by
  have hs : atomSpan ⟨3608,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3608,by decide⟩ = (⟨11146331,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3608,by decide⟩ = (⟨445860469,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3608_0_0j0
  · exact n3608_0_0j1
  · exact n3608_0_0j2
  · exact n3608_0_0j3
  · exact n3608_0_0j4
  · exact n3608_0_0j5
  · exact n3608_0_0j6
  · exact n3608_0_0j7
  · exact n3608_0_0j8
  · exact n3608_0_0j9
  · exact n3608_0_0j10
private theorem n3609_0_0j0 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t0
private theorem n3609_0_0j1 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t1
private theorem n3609_0_0j2 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t2
private theorem n3609_0_0j3 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t3
private theorem n3609_0_0j5 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t5
private theorem n3609_0_0j6 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3609_0_0v (fun _ => activeSpan125) n3609_0_0t6
private theorem n3609_0_0j7 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t7
private theorem n3609_0_0j8 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t8
private theorem n3609_0_0j9 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3609_0_0v (by simp) n3609_0_0t9
private theorem n3609_0_0j4 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3609_valid endpointValue3610_valid endpointPass3609_4
private theorem n3609_0_0j10 : SpanFeatureComponent (atomOwner ⟨3609,by decide⟩) 125 (⟨445860469,707788800,by decide,by decide⟩ : ℚ) (⟨10321,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3609_valid endpointValue3610_valid endpointPass3609_10
theorem atomReplay3609 : Numerics.SpanFeatureBounds (atomOwner ⟨3609,by decide⟩) (atomSpan ⟨3609,by decide⟩) (atomLeft ⟨3609,by decide⟩) (atomRight ⟨3609,by decide⟩) := by
  have hs : atomSpan ⟨3609,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3609,by decide⟩ = (⟨445860469,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3609,by decide⟩ = (⟨10321,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3609_0_0j0
  · exact n3609_0_0j1
  · exact n3609_0_0j2
  · exact n3609_0_0j3
  · exact n3609_0_0j4
  · exact n3609_0_0j5
  · exact n3609_0_0j6
  · exact n3609_0_0j7
  · exact n3609_0_0j8
  · exact n3609_0_0j9
  · exact n3609_0_0j10
private theorem n3610_0_0j0 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t0
private theorem n3610_0_0j1 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t1
private theorem n3610_0_0j2 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t2
private theorem n3610_0_0j3 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t3
private theorem n3610_0_0j5 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t5
private theorem n3610_0_0j6 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3610_0_0v (fun _ => activeSpan125) n3610_0_0t6
private theorem n3610_0_0j7 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t7
private theorem n3610_0_0j8 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t8
private theorem n3610_0_0j9 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3610_0_0v (by simp) n3610_0_0t9
private theorem n3610_0_0j4 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3610_valid endpointValue3611_valid endpointPass3610_4
private theorem n3610_0_0j10 : SpanFeatureComponent (atomOwner ⟨3610,by decide⟩) 125 (⟨10321,16384,by decide,by decide⟩ : ℚ) (⟨445873427,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3610_valid endpointValue3611_valid endpointPass3610_10
theorem atomReplay3610 : Numerics.SpanFeatureBounds (atomOwner ⟨3610,by decide⟩) (atomSpan ⟨3610,by decide⟩) (atomLeft ⟨3610,by decide⟩) (atomRight ⟨3610,by decide⟩) := by
  have hs : atomSpan ⟨3610,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3610,by decide⟩ = (⟨10321,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3610,by decide⟩ = (⟨445873427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3610_0_0j0
  · exact n3610_0_0j1
  · exact n3610_0_0j2
  · exact n3610_0_0j3
  · exact n3610_0_0j4
  · exact n3610_0_0j5
  · exact n3610_0_0j6
  · exact n3610_0_0j7
  · exact n3610_0_0j8
  · exact n3610_0_0j9
  · exact n3610_0_0j10
private theorem n3611_0_0j0 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t0
private theorem n3611_0_0j1 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t1
private theorem n3611_0_0j2 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t2
private theorem n3611_0_0j3 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t3
private theorem n3611_0_0j5 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t5
private theorem n3611_0_0j6 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3611_0_0v (fun _ => activeSpan125) n3611_0_0t6
private theorem n3611_0_0j7 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t7
private theorem n3611_0_0j8 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t8
private theorem n3611_0_0j9 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3611_0_0v (by simp) n3611_0_0t9
private theorem n3611_0_0j4 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3611_valid endpointValue3612_valid endpointPass3611_4
private theorem n3611_0_0j10 : SpanFeatureComponent (atomOwner ⟨3611,by decide⟩) 125 (⟨445873427,707788800,by decide,by decide⟩ : ℚ) (⟨55734893,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3611_valid endpointValue3612_valid endpointPass3611_10
theorem atomReplay3611 : Numerics.SpanFeatureBounds (atomOwner ⟨3611,by decide⟩) (atomSpan ⟨3611,by decide⟩) (atomLeft ⟨3611,by decide⟩) (atomRight ⟨3611,by decide⟩) := by
  have hs : atomSpan ⟨3611,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3611,by decide⟩ = (⟨445873427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3611,by decide⟩ = (⟨55734893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3611_0_0j0
  · exact n3611_0_0j1
  · exact n3611_0_0j2
  · exact n3611_0_0j3
  · exact n3611_0_0j4
  · exact n3611_0_0j5
  · exact n3611_0_0j6
  · exact n3611_0_0j7
  · exact n3611_0_0j8
  · exact n3611_0_0j9
  · exact n3611_0_0j10
private theorem n3612_0_0j0 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t0
private theorem n3612_0_0j1 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t1
private theorem n3612_0_0j2 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t2
private theorem n3612_0_0j3 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t3
private theorem n3612_0_0j5 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t5
private theorem n3612_0_0j6 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3612_0_0v (fun _ => activeSpan125) n3612_0_0t6
private theorem n3612_0_0j7 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t7
private theorem n3612_0_0j8 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t8
private theorem n3612_0_0j9 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3612_0_0v (by simp) n3612_0_0t9
private theorem n3612_0_0j4 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3612_valid endpointValue3613_valid endpointPass3612_4
private theorem n3612_0_0j10 : SpanFeatureComponent (atomOwner ⟨3612,by decide⟩) 125 (⟨55734893,88473600,by decide,by decide⟩ : ℚ) (⟨870877,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3612_valid endpointValue3613_valid endpointPass3612_10
theorem atomReplay3612 : Numerics.SpanFeatureBounds (atomOwner ⟨3612,by decide⟩) (atomSpan ⟨3612,by decide⟩) (atomLeft ⟨3612,by decide⟩) (atomRight ⟨3612,by decide⟩) := by
  have hs : atomSpan ⟨3612,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3612,by decide⟩ = (⟨55734893,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3612,by decide⟩ = (⟨870877,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3612_0_0j0
  · exact n3612_0_0j1
  · exact n3612_0_0j2
  · exact n3612_0_0j3
  · exact n3612_0_0j4
  · exact n3612_0_0j5
  · exact n3612_0_0j6
  · exact n3612_0_0j7
  · exact n3612_0_0j8
  · exact n3612_0_0j9
  · exact n3612_0_0j10
private theorem n3613_0_0j0 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t0
private theorem n3613_0_0j1 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t1
private theorem n3613_0_0j2 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t2
private theorem n3613_0_0j3 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t3
private theorem n3613_0_0j5 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t5
private theorem n3613_0_0j6 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3613_0_0v (fun _ => activeSpan125) n3613_0_0t6
private theorem n3613_0_0j7 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t7
private theorem n3613_0_0j8 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t8
private theorem n3613_0_0j9 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3613_0_0v (by simp) n3613_0_0t9
private theorem n3613_0_0j4 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3613_valid endpointValue3614_valid endpointPass3613_4
private theorem n3613_0_0j10 : SpanFeatureComponent (atomOwner ⟨3613,by decide⟩) 125 (⟨870877,1382400,by decide,by decide⟩ : ℚ) (⟨2064337,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3613_valid endpointValue3614_valid endpointPass3613_10
theorem atomReplay3613 : Numerics.SpanFeatureBounds (atomOwner ⟨3613,by decide⟩) (atomSpan ⟨3613,by decide⟩) (atomLeft ⟨3613,by decide⟩) (atomRight ⟨3613,by decide⟩) := by
  have hs : atomSpan ⟨3613,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3613,by decide⟩ = (⟨870877,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3613,by decide⟩ = (⟨2064337,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3613_0_0j0
  · exact n3613_0_0j1
  · exact n3613_0_0j2
  · exact n3613_0_0j3
  · exact n3613_0_0j4
  · exact n3613_0_0j5
  · exact n3613_0_0j6
  · exact n3613_0_0j7
  · exact n3613_0_0j8
  · exact n3613_0_0j9
  · exact n3613_0_0j10
private theorem n3614_0_0j0 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t0
private theorem n3614_0_0j1 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t1
private theorem n3614_0_0j2 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t2
private theorem n3614_0_0j3 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t3
private theorem n3614_0_0j5 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t5
private theorem n3614_0_0j6 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3614_0_0v (fun _ => activeSpan125) n3614_0_0t6
private theorem n3614_0_0j7 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t7
private theorem n3614_0_0j8 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t8
private theorem n3614_0_0j9 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3614_0_0v (by simp) n3614_0_0t9
private theorem n3614_0_0j4 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3614_valid endpointValue3615_valid endpointPass3614_4
private theorem n3614_0_0j10 : SpanFeatureComponent (atomOwner ⟨3614,by decide⟩) 125 (⟨2064337,3276800,by decide,by decide⟩ : ℚ) (⟨278689,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3614_valid endpointValue3615_valid endpointPass3614_10
theorem atomReplay3614 : Numerics.SpanFeatureBounds (atomOwner ⟨3614,by decide⟩) (atomSpan ⟨3614,by decide⟩) (atomLeft ⟨3614,by decide⟩) (atomRight ⟨3614,by decide⟩) := by
  have hs : atomSpan ⟨3614,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3614,by decide⟩ = (⟨2064337,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3614,by decide⟩ = (⟨278689,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3614_0_0j0
  · exact n3614_0_0j1
  · exact n3614_0_0j2
  · exact n3614_0_0j3
  · exact n3614_0_0j4
  · exact n3614_0_0j5
  · exact n3614_0_0j6
  · exact n3614_0_0j7
  · exact n3614_0_0j8
  · exact n3614_0_0j9
  · exact n3614_0_0j10
private theorem n3615_0_0j0 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t0
private theorem n3615_0_0j1 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t1
private theorem n3615_0_0j2 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t2
private theorem n3615_0_0j3 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t3
private theorem n3615_0_0j5 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t5
private theorem n3615_0_0j6 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3615_0_0v (fun _ => activeSpan125) n3615_0_0t6
private theorem n3615_0_0j7 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t7
private theorem n3615_0_0j8 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t8
private theorem n3615_0_0j9 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3615_0_0v (by simp) n3615_0_0t9
private theorem n3615_0_0j4 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3615_valid endpointValue3616_valid endpointPass3615_4
private theorem n3615_0_0j10 : SpanFeatureComponent (atomOwner ⟨3615,by decide⟩) 125 (⟨278689,442368,by decide,by decide⟩ : ℚ) (⟨63,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3615_valid endpointValue3616_valid endpointPass3615_10
theorem atomReplay3615 : Numerics.SpanFeatureBounds (atomOwner ⟨3615,by decide⟩) (atomSpan ⟨3615,by decide⟩) (atomLeft ⟨3615,by decide⟩) (atomRight ⟨3615,by decide⟩) := by
  have hs : atomSpan ⟨3615,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3615,by decide⟩ = (⟨278689,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3615,by decide⟩ = (⟨63,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3615_0_0j0
  · exact n3615_0_0j1
  · exact n3615_0_0j2
  · exact n3615_0_0j3
  · exact n3615_0_0j4
  · exact n3615_0_0j5
  · exact n3615_0_0j6
  · exact n3615_0_0j7
  · exact n3615_0_0j8
  · exact n3615_0_0j9
  · exact n3615_0_0j10

theorem replayPart112 : CoversIndices AtomReplayed 3584 3616 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3584 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3584
  · intro h
    exact atomReplay3585
  · intro h
    exact atomReplay3586
  · intro h
    exact atomReplay3587
  · intro h
    exact atomReplay3588
  · intro h
    exact atomReplay3589
  · intro h
    exact atomReplay3590
  · intro h
    exact atomReplay3591
  · intro h
    exact atomReplay3592
  · intro h
    exact atomReplay3593
  · intro h
    exact atomReplay3594
  · intro h
    exact atomReplay3595
  · intro h
    exact atomReplay3596
  · intro h
    exact atomReplay3597
  · intro h
    exact atomReplay3598
  · intro h
    exact atomReplay3599
  · intro h
    exact atomReplay3600
  · intro h
    exact atomReplay3601
  · intro h
    exact atomReplay3602
  · intro h
    exact atomReplay3603
  · intro h
    exact atomReplay3604
  · intro h
    exact atomReplay3605
  · intro h
    exact atomReplay3606
  · intro h
    exact atomReplay3607
  · intro h
    exact atomReplay3608
  · intro h
    exact atomReplay3609
  · intro h
    exact atomReplay3610
  · intro h
    exact atomReplay3611
  · intro h
    exact atomReplay3612
  · intro h
    exact atomReplay3613
  · intro h
    exact atomReplay3614
  · intro h
    exact atomReplay3615
end Frankl.CertificateFeature
