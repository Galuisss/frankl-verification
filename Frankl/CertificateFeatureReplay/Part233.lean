import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part233
import Frankl.CertificateFeatureReplay.Part231
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7456_0_0j0 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t0
private theorem n7456_0_0j1 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t1
private theorem n7456_0_0j2 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t2
private theorem n7456_0_0j3 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t3
private theorem n7456_0_0j5 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t5
private theorem n7456_0_0j6 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7456_0_0v (fun _ => activeSpan132) n7456_0_0t6
private theorem n7456_0_0j7 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t7
private theorem n7456_0_0j8 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t8
private theorem n7456_0_0j9 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7456_0_0v (by simp) n7456_0_0t9
private theorem n7456_0_0j4 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7456_valid endpointValue7457_valid endpointPass7456_4
private theorem n7456_0_0j10 : SpanFeatureComponent (atomOwner ⟨7456,by decide⟩) 132 (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7456_valid endpointValue7457_valid endpointPass7456_10
theorem atomReplay7456 : Numerics.SpanFeatureBounds (atomOwner ⟨7456,by decide⟩) (atomSpan ⟨7456,by decide⟩) (atomLeft ⟨7456,by decide⟩) (atomRight ⟨7456,by decide⟩) := by
  have hs : atomSpan ⟨7456,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7456,by decide⟩ = (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7456,by decide⟩ = (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7456_0_0j0
  · exact n7456_0_0j1
  · exact n7456_0_0j2
  · exact n7456_0_0j3
  · exact n7456_0_0j4
  · exact n7456_0_0j5
  · exact n7456_0_0j6
  · exact n7456_0_0j7
  · exact n7456_0_0j8
  · exact n7456_0_0j9
  · exact n7456_0_0j10
private theorem n7457_0_0j0 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t0
private theorem n7457_0_0j1 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t1
private theorem n7457_0_0j2 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t2
private theorem n7457_0_0j3 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t3
private theorem n7457_0_0j5 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t5
private theorem n7457_0_0j6 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7457_0_0v (fun _ => activeSpan132) n7457_0_0t6
private theorem n7457_0_0j7 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t7
private theorem n7457_0_0j8 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t8
private theorem n7457_0_0j9 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7457_0_0v (by simp) n7457_0_0t9
private theorem n7457_0_0j4 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7457_valid endpointValue7458_valid endpointPass7457_4
private theorem n7457_0_0j10 : SpanFeatureComponent (atomOwner ⟨7457,by decide⟩) 132 (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7457_valid endpointValue7458_valid endpointPass7457_10
theorem atomReplay7457 : Numerics.SpanFeatureBounds (atomOwner ⟨7457,by decide⟩) (atomSpan ⟨7457,by decide⟩) (atomLeft ⟨7457,by decide⟩) (atomRight ⟨7457,by decide⟩) := by
  have hs : atomSpan ⟨7457,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7457,by decide⟩ = (⟨3739805351,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7457,by decide⟩ = (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7457_0_0j0
  · exact n7457_0_0j1
  · exact n7457_0_0j2
  · exact n7457_0_0j3
  · exact n7457_0_0j4
  · exact n7457_0_0j5
  · exact n7457_0_0j6
  · exact n7457_0_0j7
  · exact n7457_0_0j8
  · exact n7457_0_0j9
  · exact n7457_0_0j10
private theorem n7458_0_0j0 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t0
private theorem n7458_0_0j1 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t1
private theorem n7458_0_0j2 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t2
private theorem n7458_0_0j3 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t3
private theorem n7458_0_0j5 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t5
private theorem n7458_0_0j6 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7458_0_0v (fun _ => activeSpan132) n7458_0_0t6
private theorem n7458_0_0j7 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t7
private theorem n7458_0_0j8 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t8
private theorem n7458_0_0j9 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7458_0_0v (by simp) n7458_0_0t9
private theorem n7458_0_0j4 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7458_valid endpointValue7459_valid endpointPass7458_4
private theorem n7458_0_0j10 : SpanFeatureComponent (atomOwner ⟨7458,by decide⟩) 132 (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) (⟨467484227,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7458_valid endpointValue7459_valid endpointPass7458_10
theorem atomReplay7458 : Numerics.SpanFeatureBounds (atomOwner ⟨7458,by decide⟩) (atomSpan ⟨7458,by decide⟩) (atomLeft ⟨7458,by decide⟩) (atomRight ⟨7458,by decide⟩) := by
  have hs : atomSpan ⟨7458,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7458,by decide⟩ = (⟨1108100591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7458,by decide⟩ = (⟨467484227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7458_0_0j0
  · exact n7458_0_0j1
  · exact n7458_0_0j2
  · exact n7458_0_0j3
  · exact n7458_0_0j4
  · exact n7458_0_0j5
  · exact n7458_0_0j6
  · exact n7458_0_0j7
  · exact n7458_0_0j8
  · exact n7458_0_0j9
  · exact n7458_0_0j10
private theorem n7459_0_0j0 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t0
private theorem n7459_0_0j1 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t1
private theorem n7459_0_0j2 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t2
private theorem n7459_0_0j3 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t3
private theorem n7459_0_0j5 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t5
private theorem n7459_0_0j6 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7459_0_0v (fun _ => activeSpan132) n7459_0_0t6
private theorem n7459_0_0j7 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t7
private theorem n7459_0_0j8 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t8
private theorem n7459_0_0j9 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7459_0_0v (by simp) n7459_0_0t9
private theorem n7459_0_0j4 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7459_valid endpointValue7460_valid endpointPass7459_4
private theorem n7459_0_0j10 : SpanFeatureComponent (atomOwner ⟨7459,by decide⟩) 132 (⟨467484227,707788800,by decide,by decide⟩ : ℚ) (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7459_valid endpointValue7460_valid endpointPass7459_10
theorem atomReplay7459 : Numerics.SpanFeatureBounds (atomOwner ⟨7459,by decide⟩) (atomSpan ⟨7459,by decide⟩) (atomLeft ⟨7459,by decide⟩) (atomRight ⟨7459,by decide⟩) := by
  have hs : atomSpan ⟨7459,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7459,by decide⟩ = (⟨467484227,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7459,by decide⟩ = (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7459_0_0j0
  · exact n7459_0_0j1
  · exact n7459_0_0j2
  · exact n7459_0_0j3
  · exact n7459_0_0j4
  · exact n7459_0_0j5
  · exact n7459_0_0j6
  · exact n7459_0_0j7
  · exact n7459_0_0j8
  · exact n7459_0_0j9
  · exact n7459_0_0j10
private theorem n7460_0_0j0 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t0
private theorem n7460_0_0j1 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t1
private theorem n7460_0_0j2 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t2
private theorem n7460_0_0j3 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t3
private theorem n7460_0_0j5 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t5
private theorem n7460_0_0j6 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7460_0_0v (fun _ => activeSpan132) n7460_0_0t6
private theorem n7460_0_0j7 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t7
private theorem n7460_0_0j8 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t8
private theorem n7460_0_0j9 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7460_0_0v (by simp) n7460_0_0t9
private theorem n7460_0_0j4 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7460_valid endpointValue7461_valid endpointPass7460_4
private theorem n7460_0_0j10 : SpanFeatureComponent (atomOwner ⟨7460,by decide⟩) 132 (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) (⟨138516407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7460_valid endpointValue7461_valid endpointPass7460_10
theorem atomReplay7460 : Numerics.SpanFeatureBounds (atomOwner ⟨7460,by decide⟩) (atomSpan ⟨7460,by decide⟩) (atomLeft ⟨7460,by decide⟩) (atomRight ⟨7460,by decide⟩) := by
  have hs : atomSpan ⟨7460,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7460,by decide⟩ = (⟨5983853303,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7460,by decide⟩ = (⟨138516407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7460_0_0j0
  · exact n7460_0_0j1
  · exact n7460_0_0j2
  · exact n7460_0_0j3
  · exact n7460_0_0j4
  · exact n7460_0_0j5
  · exact n7460_0_0j6
  · exact n7460_0_0j7
  · exact n7460_0_0j8
  · exact n7460_0_0j9
  · exact n7460_0_0j10
private theorem n7461_0_0j0 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t0
private theorem n7461_0_0j1 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t1
private theorem n7461_0_0j2 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t2
private theorem n7461_0_0j3 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t3
private theorem n7461_0_0j5 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t5
private theorem n7461_0_0j6 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7461_0_0v (fun _ => activeSpan132) n7461_0_0t6
private theorem n7461_0_0j7 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t7
private theorem n7461_0_0j8 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t8
private theorem n7461_0_0j9 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7461_0_0v (by simp) n7461_0_0t9
private theorem n7461_0_0j4 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7461_valid endpointValue7462_valid endpointPass7461_4
private theorem n7461_0_0j10 : SpanFeatureComponent (atomOwner ⟨7461,by decide⟩) 132 (⟨138516407,209715200,by decide,by decide⟩ : ℚ) (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7461_valid endpointValue7462_valid endpointPass7461_10
theorem atomReplay7461 : Numerics.SpanFeatureBounds (atomOwner ⟨7461,by decide⟩) (atomSpan ⟨7461,by decide⟩) (atomLeft ⟨7461,by decide⟩) (atomRight ⟨7461,by decide⟩) := by
  have hs : atomSpan ⟨7461,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7461,by decide⟩ = (⟨138516407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7461,by decide⟩ = (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7461_0_0j0
  · exact n7461_0_0j1
  · exact n7461_0_0j2
  · exact n7461_0_0j3
  · exact n7461_0_0j4
  · exact n7461_0_0j5
  · exact n7461_0_0j6
  · exact n7461_0_0j7
  · exact n7461_0_0j8
  · exact n7461_0_0j9
  · exact n7461_0_0j10
private theorem n7462_0_0j0 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t0
private theorem n7462_0_0j1 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t1
private theorem n7462_0_0j2 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t2
private theorem n7462_0_0j3 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t3
private theorem n7462_0_0j5 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t5
private theorem n7462_0_0j6 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7462_0_0v (fun _ => activeSpan132) n7462_0_0t6
private theorem n7462_0_0j7 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t7
private theorem n7462_0_0j8 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t8
private theorem n7462_0_0j9 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7462_0_0v (by simp) n7462_0_0t9
private theorem n7462_0_0j4 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7462_valid endpointValue7463_valid endpointPass7462_4
private theorem n7462_0_0j10 : SpanFeatureComponent (atomOwner ⟨7462,by decide⟩) 132 (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) (⟨58437701,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7462_valid endpointValue7463_valid endpointPass7462_10
theorem atomReplay7462 : Numerics.SpanFeatureBounds (atomOwner ⟨7462,by decide⟩) (atomSpan ⟨7462,by decide⟩) (atomLeft ⟨7462,by decide⟩) (atomRight ⟨7462,by decide⟩) := by
  have hs : atomSpan ⟨7462,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7462,by decide⟩ = (⟨29919822713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7462,by decide⟩ = (⟨58437701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7462_0_0j0
  · exact n7462_0_0j1
  · exact n7462_0_0j2
  · exact n7462_0_0j3
  · exact n7462_0_0j4
  · exact n7462_0_0j5
  · exact n7462_0_0j6
  · exact n7462_0_0j7
  · exact n7462_0_0j8
  · exact n7462_0_0j9
  · exact n7462_0_0j10
private theorem n7463_0_0j0 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t0
private theorem n7463_0_0j1 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t1
private theorem n7463_0_0j2 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t2
private theorem n7463_0_0j3 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t3
private theorem n7463_0_0j5 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t5
private theorem n7463_0_0j6 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7463_0_0v (fun _ => activeSpan132) n7463_0_0t6
private theorem n7463_0_0j7 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t7
private theorem n7463_0_0j8 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t8
private theorem n7463_0_0j9 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7463_0_0v (by simp) n7463_0_0t9
private theorem n7463_0_0j4 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7463_valid endpointValue7464_valid endpointPass7463_4
private theorem n7463_0_0j10 : SpanFeatureComponent (atomOwner ⟨7463,by decide⟩) 132 (⟨58437701,88473600,by decide,by decide⟩ : ℚ) (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7463_valid endpointValue7464_valid endpointPass7463_10
theorem atomReplay7463 : Numerics.SpanFeatureBounds (atomOwner ⟨7463,by decide⟩) (atomSpan ⟨7463,by decide⟩) (atomLeft ⟨7463,by decide⟩) (atomRight ⟨7463,by decide⟩) := by
  have hs : atomSpan ⟨7463,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7463,by decide⟩ = (⟨58437701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7463,by decide⟩ = (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7463_0_0j0
  · exact n7463_0_0j1
  · exact n7463_0_0j2
  · exact n7463_0_0j3
  · exact n7463_0_0j4
  · exact n7463_0_0j5
  · exact n7463_0_0j6
  · exact n7463_0_0j7
  · exact n7463_0_0j8
  · exact n7463_0_0j9
  · exact n7463_0_0j10
private theorem n7464_0_0j0 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t0
private theorem n7464_0_0j1 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t1
private theorem n7464_0_0j2 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t2
private theorem n7464_0_0j3 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t3
private theorem n7464_0_0j5 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t5
private theorem n7464_0_0j6 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7464_0_0v (fun _ => activeSpan132) n7464_0_0t6
private theorem n7464_0_0j7 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t7
private theorem n7464_0_0j8 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t8
private theorem n7464_0_0j9 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7464_0_0v (by simp) n7464_0_0t9
private theorem n7464_0_0j4 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7464_valid endpointValue7465_valid endpointPass7464_4
private theorem n7464_0_0j10 : SpanFeatureComponent (atomOwner ⟨7464,by decide⟩) 132 (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7464_valid endpointValue7465_valid endpointPass7464_10
theorem atomReplay7464 : Numerics.SpanFeatureBounds (atomOwner ⟨7464,by decide⟩) (atomSpan ⟨7464,by decide⟩) (atomLeft ⟨7464,by decide⟩) (atomRight ⟨7464,by decide⟩) := by
  have hs : atomSpan ⟨7464,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7464,by decide⟩ = (⟨1108162389,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7464,by decide⟩ = (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7464_0_0j0
  · exact n7464_0_0j1
  · exact n7464_0_0j2
  · exact n7464_0_0j3
  · exact n7464_0_0j4
  · exact n7464_0_0j5
  · exact n7464_0_0j6
  · exact n7464_0_0j7
  · exact n7464_0_0j8
  · exact n7464_0_0j9
  · exact n7464_0_0j10
private theorem n7465_0_0j0 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t0
private theorem n7465_0_0j1 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t1
private theorem n7465_0_0j2 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t2
private theorem n7465_0_0j3 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t3
private theorem n7465_0_0j5 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t5
private theorem n7465_0_0j6 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7465_0_0v (fun _ => activeSpan132) n7465_0_0t6
private theorem n7465_0_0j7 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t7
private theorem n7465_0_0j8 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t8
private theorem n7465_0_0j9 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7465_0_0v (by simp) n7465_0_0t9
private theorem n7465_0_0j4 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7465_valid endpointValue7466_valid endpointPass7465_4
private theorem n7465_0_0j10 : SpanFeatureComponent (atomOwner ⟨7465,by decide⟩) 132 (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7465_valid endpointValue7466_valid endpointPass7465_10
theorem atomReplay7465 : Numerics.SpanFeatureBounds (atomOwner ⟨7465,by decide⟩) (atomSpan ⟨7465,by decide⟩) (atomLeft ⟨7465,by decide⟩) (atomRight ⟨7465,by decide⟩) := by
  have hs : atomSpan ⟨7465,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7465,by decide⟩ = (⟨748016687,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7465,by decide⟩ = (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7465_0_0j0
  · exact n7465_0_0j1
  · exact n7465_0_0j2
  · exact n7465_0_0j3
  · exact n7465_0_0j4
  · exact n7465_0_0j5
  · exact n7465_0_0j6
  · exact n7465_0_0j7
  · exact n7465_0_0j8
  · exact n7465_0_0j9
  · exact n7465_0_0j10
private theorem n7466_0_0j0 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t0
private theorem n7466_0_0j1 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t1
private theorem n7466_0_0j2 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t2
private theorem n7466_0_0j3 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t3
private theorem n7466_0_0j5 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t5
private theorem n7466_0_0j6 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7466_0_0v (fun _ => activeSpan132) n7466_0_0t6
private theorem n7466_0_0j7 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t7
private theorem n7466_0_0j8 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t8
private theorem n7466_0_0j9 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7466_0_0v (by simp) n7466_0_0t9
private theorem n7466_0_0j4 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7466_valid endpointValue7467_valid endpointPass7466_4
private theorem n7466_0_0j10 : SpanFeatureComponent (atomOwner ⟨7466,by decide⟩) 132 (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) (⟨17315531,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7466_valid endpointValue7467_valid endpointPass7466_10
theorem atomReplay7466 : Numerics.SpanFeatureBounds (atomOwner ⟨7466,by decide⟩) (atomSpan ⟨7466,by decide⟩) (atomLeft ⟨7466,by decide⟩) (atomRight ⟨7466,by decide⟩) := by
  have hs : atomSpan ⟨7466,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7466,by decide⟩ = (⟨29920951837,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7466,by decide⟩ = (⟨17315531,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7466_0_0j0
  · exact n7466_0_0j1
  · exact n7466_0_0j2
  · exact n7466_0_0j3
  · exact n7466_0_0j4
  · exact n7466_0_0j5
  · exact n7466_0_0j6
  · exact n7466_0_0j7
  · exact n7466_0_0j8
  · exact n7466_0_0j9
  · exact n7466_0_0j10
private theorem n7467_0_0j0 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t0
private theorem n7467_0_0j1 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t1
private theorem n7467_0_0j2 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t2
private theorem n7467_0_0j3 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t3
private theorem n7467_0_0j5 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t5
private theorem n7467_0_0j6 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7467_0_0v (fun _ => activeSpan132) n7467_0_0t6
private theorem n7467_0_0j7 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t7
private theorem n7467_0_0j8 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t8
private theorem n7467_0_0j9 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7467_0_0v (by simp) n7467_0_0t9
private theorem n7467_0_0j4 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7467_valid endpointValue7468_valid endpointPass7467_4
private theorem n7467_0_0j10 : SpanFeatureComponent (atomOwner ⟨7467,by decide⟩) 132 (⟨17315531,26214400,by decide,by decide⟩ : ℚ) (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7467_valid endpointValue7468_valid endpointPass7467_10
theorem atomReplay7467 : Numerics.SpanFeatureBounds (atomOwner ⟨7467,by decide⟩) (atomSpan ⟨7467,by decide⟩) (atomLeft ⟨7467,by decide⟩) (atomRight ⟨7467,by decide⟩) := by
  have hs : atomSpan ⟨7467,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7467,by decide⟩ = (⟨17315531,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7467,by decide⟩ = (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7467_0_0j0
  · exact n7467_0_0j1
  · exact n7467_0_0j2
  · exact n7467_0_0j3
  · exact n7467_0_0j4
  · exact n7467_0_0j5
  · exact n7467_0_0j6
  · exact n7467_0_0j7
  · exact n7467_0_0j8
  · exact n7467_0_0j9
  · exact n7467_0_0j10
private theorem n7468_0_0j0 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t0
private theorem n7468_0_0j1 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t1
private theorem n7468_0_0j2 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t2
private theorem n7468_0_0j3 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t3
private theorem n7468_0_0j5 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t5
private theorem n7468_0_0j6 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7468_0_0v (fun _ => activeSpan132) n7468_0_0t6
private theorem n7468_0_0j7 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t7
private theorem n7468_0_0j8 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t8
private theorem n7468_0_0j9 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7468_0_0v (by simp) n7468_0_0t9
private theorem n7468_0_0j4 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7468_valid endpointValue7469_valid endpointPass7468_4
private theorem n7468_0_0j10 : SpanFeatureComponent (atomOwner ⟨7468,by decide⟩) 132 (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7468_valid endpointValue7469_valid endpointPass7468_10
theorem atomReplay7468 : Numerics.SpanFeatureBounds (atomOwner ⟨7468,by decide⟩) (atomSpan ⟨7468,by decide⟩) (atomLeft ⟨7468,by decide⟩) (atomRight ⟨7468,by decide⟩) := by
  have hs : atomSpan ⟨7468,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7468,by decide⟩ = (⟨29921524667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7468,by decide⟩ = (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7468_0_0j0
  · exact n7468_0_0j1
  · exact n7468_0_0j2
  · exact n7468_0_0j3
  · exact n7468_0_0j4
  · exact n7468_0_0j5
  · exact n7468_0_0j6
  · exact n7468_0_0j7
  · exact n7468_0_0j8
  · exact n7468_0_0j9
  · exact n7468_0_0j10
private theorem n7469_0_0j0 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t0
private theorem n7469_0_0j1 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t1
private theorem n7469_0_0j2 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t2
private theorem n7469_0_0j3 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t3
private theorem n7469_0_0j5 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t5
private theorem n7469_0_0j6 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7469_0_0v (fun _ => activeSpan132) n7469_0_0t6
private theorem n7469_0_0j7 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t7
private theorem n7469_0_0j8 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t8
private theorem n7469_0_0j9 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7469_0_0v (by simp) n7469_0_0t9
private theorem n7469_0_0j4 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7469_valid endpointValue7470_valid endpointPass7469_4
private theorem n7469_0_0j10 : SpanFeatureComponent (atomOwner ⟨7469,by decide⟩) 132 (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) (⟨221645207,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7469_valid endpointValue7470_valid endpointPass7469_10
theorem atomReplay7469 : Numerics.SpanFeatureBounds (atomOwner ⟨7469,by decide⟩) (atomSpan ⟨7469,by decide⟩) (atomLeft ⟨7469,by decide⟩) (atomRight ⟨7469,by decide⟩) := by
  have hs : atomSpan ⟨7469,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7469,by decide⟩ = (⟨3740226641,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7469,by decide⟩ = (⟨221645207,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7469_0_0j0
  · exact n7469_0_0j1
  · exact n7469_0_0j2
  · exact n7469_0_0j3
  · exact n7469_0_0j4
  · exact n7469_0_0j5
  · exact n7469_0_0j6
  · exact n7469_0_0j7
  · exact n7469_0_0j8
  · exact n7469_0_0j9
  · exact n7469_0_0j10
private theorem n7470_0_0j0 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t0
private theorem n7470_0_0j1 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t1
private theorem n7470_0_0j2 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t2
private theorem n7470_0_0j3 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t3
private theorem n7470_0_0j5 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t5
private theorem n7470_0_0j6 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7470_0_0v (fun _ => activeSpan132) n7470_0_0t6
private theorem n7470_0_0j7 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t7
private theorem n7470_0_0j8 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t8
private theorem n7470_0_0j9 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7470_0_0v (by simp) n7470_0_0t9
private theorem n7470_0_0j4 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7470_valid endpointValue7471_valid endpointPass7470_4
private theorem n7470_0_0j10 : SpanFeatureComponent (atomOwner ⟨7470,by decide⟩) 132 (⟨221645207,335544320,by decide,by decide⟩ : ℚ) (⟨913159,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7470_valid endpointValue7471_valid endpointPass7470_10
theorem atomReplay7470 : Numerics.SpanFeatureBounds (atomOwner ⟨7470,by decide⟩) (atomSpan ⟨7470,by decide⟩) (atomLeft ⟨7470,by decide⟩) (atomRight ⟨7470,by decide⟩) := by
  have hs : atomSpan ⟨7470,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7470,by decide⟩ = (⟨221645207,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7470,by decide⟩ = (⟨913159,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7470_0_0j0
  · exact n7470_0_0j1
  · exact n7470_0_0j2
  · exact n7470_0_0j3
  · exact n7470_0_0j4
  · exact n7470_0_0j5
  · exact n7470_0_0j6
  · exact n7470_0_0j7
  · exact n7470_0_0j8
  · exact n7470_0_0j9
  · exact n7470_0_0j10
private theorem n7471_0_0j0 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t0
private theorem n7471_0_0j1 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t1
private theorem n7471_0_0j2 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t2
private theorem n7471_0_0j3 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t3
private theorem n7471_0_0j5 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t5
private theorem n7471_0_0j6 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7471_0_0v (fun _ => activeSpan132) n7471_0_0t6
private theorem n7471_0_0j7 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t7
private theorem n7471_0_0j8 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t8
private theorem n7471_0_0j9 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7471_0_0v (by simp) n7471_0_0t9
private theorem n7471_0_0j4 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7471_valid endpointValue7472_valid endpointPass7471_4
private theorem n7471_0_0j10 : SpanFeatureComponent (atomOwner ⟨7471,by decide⟩) 132 (⟨913159,1382400,by decide,by decide⟩ : ℚ) (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7471_valid endpointValue7472_valid endpointPass7471_10
theorem atomReplay7471 : Numerics.SpanFeatureBounds (atomOwner ⟨7471,by decide⟩) (atomSpan ⟨7471,by decide⟩) (atomLeft ⟨7471,by decide⟩) (atomRight ⟨7471,by decide⟩) := by
  have hs : atomSpan ⟨7471,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7471,by decide⟩ = (⟨913159,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7471,by decide⟩ = (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7471_0_0j0
  · exact n7471_0_0j1
  · exact n7471_0_0j2
  · exact n7471_0_0j3
  · exact n7471_0_0j4
  · exact n7471_0_0j5
  · exact n7471_0_0j6
  · exact n7471_0_0j7
  · exact n7471_0_0j8
  · exact n7471_0_0j9
  · exact n7471_0_0j10
private theorem n7472_0_0j0 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t0
private theorem n7472_0_0j1 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t1
private theorem n7472_0_0j2 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t2
private theorem n7472_0_0j3 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t3
private theorem n7472_0_0j5 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t5
private theorem n7472_0_0j6 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7472_0_0v (fun _ => activeSpan132) n7472_0_0t6
private theorem n7472_0_0j7 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t7
private theorem n7472_0_0j8 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t8
private theorem n7472_0_0j9 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7472_0_0v (by simp) n7472_0_0t9
private theorem n7472_0_0j4 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7472_valid endpointValue7473_valid endpointPass7472_4
private theorem n7472_0_0j10 : SpanFeatureComponent (atomOwner ⟨7472,by decide⟩) 132 (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) (⟨138532317,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7472_valid endpointValue7473_valid endpointPass7472_10
theorem atomReplay7472 : Numerics.SpanFeatureBounds (atomOwner ⟨7472,by decide⟩) (atomSpan ⟨7472,by decide⟩) (atomLeft ⟨7472,by decide⟩) (atomRight ⟨7472,by decide⟩) := by
  have hs : atomSpan ⟨7472,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7472,by decide⟩ = (⟨29922686623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7472,by decide⟩ = (⟨138532317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7472_0_0j0
  · exact n7472_0_0j1
  · exact n7472_0_0j2
  · exact n7472_0_0j3
  · exact n7472_0_0j4
  · exact n7472_0_0j5
  · exact n7472_0_0j6
  · exact n7472_0_0j7
  · exact n7472_0_0j8
  · exact n7472_0_0j9
  · exact n7472_0_0j10
private theorem n7473_0_0j0 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t0
private theorem n7473_0_0j1 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t1
private theorem n7473_0_0j2 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t2
private theorem n7473_0_0j3 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t3
private theorem n7473_0_0j5 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t5
private theorem n7473_0_0j6 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7473_0_0v (fun _ => activeSpan132) n7473_0_0t6
private theorem n7473_0_0j7 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t7
private theorem n7473_0_0j8 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t8
private theorem n7473_0_0j9 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7473_0_0v (by simp) n7473_0_0t9
private theorem n7473_0_0j4 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7473_valid endpointValue7474_valid endpointPass7473_4
private theorem n7473_0_0j10 : SpanFeatureComponent (atomOwner ⟨7473,by decide⟩) 132 (⟨138532317,209715200,by decide,by decide⟩ : ℚ) (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7473_valid endpointValue7474_valid endpointPass7473_10
theorem atomReplay7473 : Numerics.SpanFeatureBounds (atomOwner ⟨7473,by decide⟩) (atomSpan ⟨7473,by decide⟩) (atomLeft ⟨7473,by decide⟩) (atomRight ⟨7473,by decide⟩) := by
  have hs : atomSpan ⟨7473,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7473,by decide⟩ = (⟨138532317,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7473,by decide⟩ = (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7473_0_0j0
  · exact n7473_0_0j1
  · exact n7473_0_0j2
  · exact n7473_0_0j3
  · exact n7473_0_0j4
  · exact n7473_0_0j5
  · exact n7473_0_0j6
  · exact n7473_0_0j7
  · exact n7473_0_0j8
  · exact n7473_0_0j9
  · exact n7473_0_0j10
private theorem n7474_0_0j0 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t0
private theorem n7474_0_0j1 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t1
private theorem n7474_0_0j2 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t2
private theorem n7474_0_0j3 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t3
private theorem n7474_0_0j5 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t5
private theorem n7474_0_0j6 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7474_0_0v (fun _ => activeSpan132) n7474_0_0t6
private theorem n7474_0_0j7 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t7
private theorem n7474_0_0j8 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t8
private theorem n7474_0_0j9 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7474_0_0v (by simp) n7474_0_0t9
private theorem n7474_0_0j4 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7474_valid endpointValue7475_valid endpointPass7474_4
private theorem n7474_0_0j10 : SpanFeatureComponent (atomOwner ⟨7474,by decide⟩) 132 (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) (⟨93511163,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7474_valid endpointValue7475_valid endpointPass7474_10
theorem atomReplay7474 : Numerics.SpanFeatureBounds (atomOwner ⟨7474,by decide⟩) (atomSpan ⟨7474,by decide⟩) (atomLeft ⟨7474,by decide⟩) (atomRight ⟨7474,by decide⟩) := by
  have hs : atomSpan ⟨7474,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7474,by decide⟩ = (⟨29923275653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7474,by decide⟩ = (⟨93511163,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7474_0_0j0
  · exact n7474_0_0j1
  · exact n7474_0_0j2
  · exact n7474_0_0j3
  · exact n7474_0_0j4
  · exact n7474_0_0j5
  · exact n7474_0_0j6
  · exact n7474_0_0j7
  · exact n7474_0_0j8
  · exact n7474_0_0j9
  · exact n7474_0_0j10
private theorem n7475_0_0j0 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t0
private theorem n7475_0_0j1 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t1
private theorem n7475_0_0j2 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t2
private theorem n7475_0_0j3 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t3
private theorem n7475_0_0j5 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t5
private theorem n7475_0_0j6 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7475_0_0v (fun _ => activeSpan132) n7475_0_0t6
private theorem n7475_0_0j7 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t7
private theorem n7475_0_0j8 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t8
private theorem n7475_0_0j9 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7475_0_0v (by simp) n7475_0_0t9
private theorem n7475_0_0j4 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7475_valid endpointValue7476_valid endpointPass7475_4
private theorem n7475_0_0j10 : SpanFeatureComponent (atomOwner ⟨7475,by decide⟩) 132 (⟨93511163,141557760,by decide,by decide⟩ : ℚ) (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7475_valid endpointValue7476_valid endpointPass7475_10
theorem atomReplay7475 : Numerics.SpanFeatureBounds (atomOwner ⟨7475,by decide⟩) (atomSpan ⟨7475,by decide⟩) (atomLeft ⟨7475,by decide⟩) (atomRight ⟨7475,by decide⟩) := by
  have hs : atomSpan ⟨7475,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7475,by decide⟩ = (⟨93511163,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7475,by decide⟩ = (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7475_0_0j0
  · exact n7475_0_0j1
  · exact n7475_0_0j2
  · exact n7475_0_0j3
  · exact n7475_0_0j4
  · exact n7475_0_0j5
  · exact n7475_0_0j6
  · exact n7475_0_0j7
  · exact n7475_0_0j8
  · exact n7475_0_0j9
  · exact n7475_0_0j10
private theorem n7476_0_0j0 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t0
private theorem n7476_0_0j1 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t1
private theorem n7476_0_0j2 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t2
private theorem n7476_0_0j3 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t3
private theorem n7476_0_0j5 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t5
private theorem n7476_0_0j6 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7476_0_0v (fun _ => activeSpan132) n7476_0_0t6
private theorem n7476_0_0j7 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t7
private theorem n7476_0_0j8 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t8
private theorem n7476_0_0j9 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7476_0_0v (by simp) n7476_0_0t9
private theorem n7476_0_0j4 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7476_valid endpointValue7477_valid endpointPass7476_4
private theorem n7476_0_0j10 : SpanFeatureComponent (atomOwner ⟨7476,by decide⟩) 132 (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7476_valid endpointValue7477_valid endpointPass7476_10
theorem atomReplay7476 : Numerics.SpanFeatureBounds (atomOwner ⟨7476,by decide⟩) (atomSpan ⟨7476,by decide⟩) (atomLeft ⟨7476,by decide⟩) (atomRight ⟨7476,by decide⟩) := by
  have hs : atomSpan ⟨7476,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7476,by decide⟩ = (⟨1108291481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7476,by decide⟩ = (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7476_0_0j0
  · exact n7476_0_0j1
  · exact n7476_0_0j2
  · exact n7476_0_0j3
  · exact n7476_0_0j4
  · exact n7476_0_0j5
  · exact n7476_0_0j6
  · exact n7476_0_0j7
  · exact n7476_0_0j8
  · exact n7476_0_0j9
  · exact n7476_0_0j10
private theorem n7477_0_0j0 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t0
private theorem n7477_0_0j1 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t1
private theorem n7477_0_0j2 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t2
private theorem n7477_0_0j3 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t3
private theorem n7477_0_0j5 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t5
private theorem n7477_0_0j6 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7477_0_0v (fun _ => activeSpan132) n7477_0_0t6
private theorem n7477_0_0j7 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t7
private theorem n7477_0_0j8 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t8
private theorem n7477_0_0j9 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7477_0_0v (by simp) n7477_0_0t9
private theorem n7477_0_0j4 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7477_valid endpointValue7478_valid endpointPass7477_4
private theorem n7477_0_0j10 : SpanFeatureComponent (atomOwner ⟨7477,by decide⟩) 132 (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7477_valid endpointValue7478_valid endpointPass7477_10
theorem atomReplay7477 : Numerics.SpanFeatureBounds (atomOwner ⟨7477,by decide⟩) (atomSpan ⟨7477,by decide⟩) (atomLeft ⟨7477,by decide⟩) (atomRight ⟨7477,by decide⟩) := by
  have hs : atomSpan ⟨7477,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7477,by decide⟩ = (⟨3740521141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7477,by decide⟩ = (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7477_0_0j0
  · exact n7477_0_0j1
  · exact n7477_0_0j2
  · exact n7477_0_0j3
  · exact n7477_0_0j4
  · exact n7477_0_0j5
  · exact n7477_0_0j6
  · exact n7477_0_0j7
  · exact n7477_0_0j8
  · exact n7477_0_0j9
  · exact n7477_0_0j10
private theorem n7478_0_0j0 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t0
private theorem n7478_0_0j1 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t1
private theorem n7478_0_0j2 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t2
private theorem n7478_0_0j3 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t3
private theorem n7478_0_0j5 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t5
private theorem n7478_0_0j6 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7478_0_0v (fun _ => activeSpan132) n7478_0_0t6
private theorem n7478_0_0j7 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t7
private theorem n7478_0_0j8 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t8
private theorem n7478_0_0j9 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7478_0_0v (by simp) n7478_0_0t9
private theorem n7478_0_0j4 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7478_valid endpointValue7479_valid endpointPass7478_4
private theorem n7478_0_0j10 : SpanFeatureComponent (atomOwner ⟨7478,by decide⟩) 132 (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) (⟨2164697,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7478_valid endpointValue7479_valid endpointPass7478_10
theorem atomReplay7478 : Numerics.SpanFeatureBounds (atomOwner ⟨7478,by decide⟩) (atomSpan ⟨7478,by decide⟩) (atomLeft ⟨7478,by decide⟩) (atomRight ⟨7478,by decide⟩) := by
  have hs : atomSpan ⟨7478,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7478,by decide⟩ = (⟨29924469577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7478,by decide⟩ = (⟨2164697,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7478_0_0j0
  · exact n7478_0_0j1
  · exact n7478_0_0j2
  · exact n7478_0_0j3
  · exact n7478_0_0j4
  · exact n7478_0_0j5
  · exact n7478_0_0j6
  · exact n7478_0_0j7
  · exact n7478_0_0j8
  · exact n7478_0_0j9
  · exact n7478_0_0j10
private theorem n7479_0_0j0 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t0
private theorem n7479_0_0j1 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t1
private theorem n7479_0_0j2 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t2
private theorem n7479_0_0j3 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t3
private theorem n7479_0_0j5 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t5
private theorem n7479_0_0j6 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7479_0_0v (fun _ => activeSpan132) n7479_0_0t6
private theorem n7479_0_0j7 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t7
private theorem n7479_0_0j8 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t8
private theorem n7479_0_0j9 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7479_0_0v (by simp) n7479_0_0t9
private theorem n7479_0_0j4 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7479_valid endpointValue7480_valid endpointPass7479_4
private theorem n7479_0_0j10 : SpanFeatureComponent (atomOwner ⟨7479,by decide⟩) 132 (⟨2164697,3276800,by decide,by decide⟩ : ℚ) (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7479_valid endpointValue7480_valid endpointPass7479_10
theorem atomReplay7479 : Numerics.SpanFeatureBounds (atomOwner ⟨7479,by decide⟩) (atomSpan ⟨7479,by decide⟩) (atomLeft ⟨7479,by decide⟩) (atomRight ⟨7479,by decide⟩) := by
  have hs : atomSpan ⟨7479,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7479,by decide⟩ = (⟨2164697,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7479,by decide⟩ = (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7479_0_0j0
  · exact n7479_0_0j1
  · exact n7479_0_0j2
  · exact n7479_0_0j3
  · exact n7479_0_0j4
  · exact n7479_0_0j5
  · exact n7479_0_0j6
  · exact n7479_0_0j7
  · exact n7479_0_0j8
  · exact n7479_0_0j9
  · exact n7479_0_0j10
private theorem n7480_0_0j0 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t0
private theorem n7480_0_0j1 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t1
private theorem n7480_0_0j2 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t2
private theorem n7480_0_0j3 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t3
private theorem n7480_0_0j5 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t5
private theorem n7480_0_0j6 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7480_0_0v (fun _ => activeSpan132) n7480_0_0t6
private theorem n7480_0_0j7 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t7
private theorem n7480_0_0j8 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t8
private theorem n7480_0_0j9 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7480_0_0v (by simp) n7480_0_0t9
private theorem n7480_0_0j4 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7480_valid endpointValue7481_valid endpointPass7480_4
private theorem n7480_0_0j10 : SpanFeatureComponent (atomOwner ⟨7480,by decide⟩) 132 (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7480_valid endpointValue7481_valid endpointPass7480_10
theorem atomReplay7480 : Numerics.SpanFeatureBounds (atomOwner ⟨7480,by decide⟩) (atomSpan ⟨7480,by decide⟩) (atomLeft ⟨7480,by decide⟩) (atomRight ⟨7480,by decide⟩) := by
  have hs : atomSpan ⟨7480,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7480,by decide⟩ = (⟨1197002975,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7480,by decide⟩ = (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7480_0_0j0
  · exact n7480_0_0j1
  · exact n7480_0_0j2
  · exact n7480_0_0j3
  · exact n7480_0_0j4
  · exact n7480_0_0j5
  · exact n7480_0_0j6
  · exact n7480_0_0j7
  · exact n7480_0_0j8
  · exact n7480_0_0j9
  · exact n7480_0_0j10
private theorem n7481_0_0j0 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t0
private theorem n7481_0_0j1 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t1
private theorem n7481_0_0j2 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t2
private theorem n7481_0_0j3 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t3
private theorem n7481_0_0j5 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t5
private theorem n7481_0_0j6 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7481_0_0v (fun _ => activeSpan132) n7481_0_0t6
private theorem n7481_0_0j7 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t7
private theorem n7481_0_0j8 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t8
private theorem n7481_0_0j9 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7481_0_0v (by simp) n7481_0_0t9
private theorem n7481_0_0j4 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7481_valid endpointValue7482_valid endpointPass7481_4
private theorem n7481_0_0j10 : SpanFeatureComponent (atomOwner ⟨7481,by decide⟩) 132 (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7481_valid endpointValue7482_valid endpointPass7481_10
theorem atomReplay7481 : Numerics.SpanFeatureBounds (atomOwner ⟨7481,by decide⟩) (atomSpan ⟨7481,by decide⟩) (atomLeft ⟨7481,by decide⟩) (atomRight ⟨7481,by decide⟩) := by
  have hs : atomSpan ⟨7481,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7481,by decide⟩ = (⟨3740672339,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7481,by decide⟩ = (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7481_0_0j0
  · exact n7481_0_0j1
  · exact n7481_0_0j2
  · exact n7481_0_0j3
  · exact n7481_0_0j4
  · exact n7481_0_0j5
  · exact n7481_0_0j6
  · exact n7481_0_0j7
  · exact n7481_0_0j8
  · exact n7481_0_0j9
  · exact n7481_0_0j10
private theorem n7482_0_0j0 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t0
private theorem n7482_0_0j1 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t1
private theorem n7482_0_0j2 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t2
private theorem n7482_0_0j3 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t3
private theorem n7482_0_0j5 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t5
private theorem n7482_0_0j6 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7482_0_0v (fun _ => activeSpan132) n7482_0_0t6
private theorem n7482_0_0j7 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t7
private theorem n7482_0_0j8 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t8
private theorem n7482_0_0j9 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7482_0_0v (by simp) n7482_0_0t9
private theorem n7482_0_0j4 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7482_valid endpointValue7483_valid endpointPass7482_4
private theorem n7482_0_0j10 : SpanFeatureComponent (atomOwner ⟨7482,by decide⟩) 132 (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) (⟨467593613,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7482_valid endpointValue7483_valid endpointPass7482_10
theorem atomReplay7482 : Numerics.SpanFeatureBounds (atomOwner ⟨7482,by decide⟩) (atomSpan ⟨7482,by decide⟩) (atomLeft ⟨7482,by decide⟩) (atomRight ⟨7482,by decide⟩) := by
  have hs : atomSpan ⟨7482,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7482,by decide⟩ = (⟨1108358679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7482,by decide⟩ = (⟨467593613,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7482_0_0j0
  · exact n7482_0_0j1
  · exact n7482_0_0j2
  · exact n7482_0_0j3
  · exact n7482_0_0j4
  · exact n7482_0_0j5
  · exact n7482_0_0j6
  · exact n7482_0_0j7
  · exact n7482_0_0j8
  · exact n7482_0_0j9
  · exact n7482_0_0j10
private theorem n7483_0_0j0 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t0
private theorem n7483_0_0j1 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t1
private theorem n7483_0_0j2 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t2
private theorem n7483_0_0j3 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t3
private theorem n7483_0_0j5 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t5
private theorem n7483_0_0j6 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7483_0_0v (fun _ => activeSpan132) n7483_0_0t6
private theorem n7483_0_0j7 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t7
private theorem n7483_0_0j8 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t8
private theorem n7483_0_0j9 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7483_0_0v (by simp) n7483_0_0t9
private theorem n7483_0_0j4 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7483_valid endpointValue7484_valid endpointPass7483_4
private theorem n7483_0_0j10 : SpanFeatureComponent (atomOwner ⟨7483,by decide⟩) 132 (⟨467593613,707788800,by decide,by decide⟩ : ℚ) (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7483_valid endpointValue7484_valid endpointPass7483_10
theorem atomReplay7483 : Numerics.SpanFeatureBounds (atomOwner ⟨7483,by decide⟩) (atomSpan ⟨7483,by decide⟩) (atomLeft ⟨7483,by decide⟩) (atomRight ⟨7483,by decide⟩) := by
  have hs : atomSpan ⟨7483,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7483,by decide⟩ = (⟨467593613,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7483,by decide⟩ = (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7483_0_0j0
  · exact n7483_0_0j1
  · exact n7483_0_0j2
  · exact n7483_0_0j3
  · exact n7483_0_0j4
  · exact n7483_0_0j5
  · exact n7483_0_0j6
  · exact n7483_0_0j7
  · exact n7483_0_0j8
  · exact n7483_0_0j9
  · exact n7483_0_0j10
private theorem n7484_0_0j0 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t0
private theorem n7484_0_0j1 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t1
private theorem n7484_0_0j2 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t2
private theorem n7484_0_0j3 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t3
private theorem n7484_0_0j5 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t5
private theorem n7484_0_0j6 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7484_0_0v (fun _ => activeSpan132) n7484_0_0t6
private theorem n7484_0_0j7 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t7
private theorem n7484_0_0j8 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t8
private theorem n7484_0_0j9 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7484_0_0v (by simp) n7484_0_0t9
private theorem n7484_0_0j4 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7484_valid endpointValue7485_valid endpointPass7484_4
private theorem n7484_0_0j10 : SpanFeatureComponent (atomOwner ⟨7484,by decide⟩) 132 (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) (⟨27709823,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7484_valid endpointValue7485_valid endpointPass7484_10
theorem atomReplay7484 : Numerics.SpanFeatureBounds (atomOwner ⟨7484,by decide⟩) (atomSpan ⟨7484,by decide⟩) (atomLeft ⟨7484,by decide⟩) (atomRight ⟨7484,by decide⟩) := by
  have hs : atomSpan ⟨7484,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7484,by decide⟩ = (⟨29926299403,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7484,by decide⟩ = (⟨27709823,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7484_0_0j0
  · exact n7484_0_0j1
  · exact n7484_0_0j2
  · exact n7484_0_0j3
  · exact n7484_0_0j4
  · exact n7484_0_0j5
  · exact n7484_0_0j6
  · exact n7484_0_0j7
  · exact n7484_0_0j8
  · exact n7484_0_0j9
  · exact n7484_0_0j10
private theorem n7485_0_0j0 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t0
private theorem n7485_0_0j1 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t1
private theorem n7485_0_0j2 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t2
private theorem n7485_0_0j3 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t3
private theorem n7485_0_0j5 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t5
private theorem n7485_0_0j6 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7485_0_0v (fun _ => activeSpan132) n7485_0_0t6
private theorem n7485_0_0j7 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t7
private theorem n7485_0_0j8 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t8
private theorem n7485_0_0j9 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7485_0_0v (by simp) n7485_0_0t9
private theorem n7485_0_0j4 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7485_valid endpointValue7486_valid endpointPass7485_4
private theorem n7485_0_0j10 : SpanFeatureComponent (atomOwner ⟨7485,by decide⟩) 132 (⟨27709823,41943040,by decide,by decide⟩ : ℚ) (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7485_valid endpointValue7486_valid endpointPass7485_10
theorem atomReplay7485 : Numerics.SpanFeatureBounds (atomOwner ⟨7485,by decide⟩) (atomSpan ⟨7485,by decide⟩) (atomLeft ⟨7485,by decide⟩) (atomRight ⟨7485,by decide⟩) := by
  have hs : atomSpan ⟨7485,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7485,by decide⟩ = (⟨27709823,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7485,by decide⟩ = (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7485_0_0j0
  · exact n7485_0_0j1
  · exact n7485_0_0j2
  · exact n7485_0_0j3
  · exact n7485_0_0j4
  · exact n7485_0_0j5
  · exact n7485_0_0j6
  · exact n7485_0_0j7
  · exact n7485_0_0j8
  · exact n7485_0_0j9
  · exact n7485_0_0j10
private theorem n7486_0_0j0 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t0
private theorem n7486_0_0j1 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t1
private theorem n7486_0_0j2 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t2
private theorem n7486_0_0j3 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t3
private theorem n7486_0_0j5 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t5
private theorem n7486_0_0j6 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7486_0_0v (fun _ => activeSpan132) n7486_0_0t6
private theorem n7486_0_0j7 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t7
private theorem n7486_0_0j8 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t8
private theorem n7486_0_0j9 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7486_0_0v (by simp) n7486_0_0t9
private theorem n7486_0_0j4 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7486_valid endpointValue7487_valid endpointPass7486_4
private theorem n7486_0_0j10 : SpanFeatureComponent (atomOwner ⟨7486,by decide⟩) 132 (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) (⟨7306453,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7486_valid endpointValue7487_valid endpointPass7486_10
theorem atomReplay7486 : Numerics.SpanFeatureBounds (atomOwner ⟨7486,by decide⟩) (atomSpan ⟨7486,by decide⟩) (atomLeft ⟨7486,by decide⟩) (atomRight ⟨7486,by decide⟩) := by
  have hs : atomSpan ⟨7486,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7486,by decide⟩ = (⟨29926919537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7486,by decide⟩ = (⟨7306453,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7486_0_0j0
  · exact n7486_0_0j1
  · exact n7486_0_0j2
  · exact n7486_0_0j3
  · exact n7486_0_0j4
  · exact n7486_0_0j5
  · exact n7486_0_0j6
  · exact n7486_0_0j7
  · exact n7486_0_0j8
  · exact n7486_0_0j9
  · exact n7486_0_0j10
private theorem n7487_0_0j0 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t0
private theorem n7487_0_0j1 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t1
private theorem n7487_0_0j2 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t2
private theorem n7487_0_0j3 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t3
private theorem n7487_0_0j5 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t5
private theorem n7487_0_0j6 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7487_0_0v (fun _ => activeSpan132) n7487_0_0t6
private theorem n7487_0_0j7 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t7
private theorem n7487_0_0j8 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t8
private theorem n7487_0_0j9 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7487_0_0v (by simp) n7487_0_0t9
private theorem n7487_0_0j4 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7487_valid endpointValue7488_valid endpointPass7487_4
private theorem n7487_0_0j10 : SpanFeatureComponent (atomOwner ⟨7487,by decide⟩) 132 (⟨7306453,11059200,by decide,by decide⟩ : ℚ) (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7487_valid endpointValue7488_valid endpointPass7487_10
theorem atomReplay7487 : Numerics.SpanFeatureBounds (atomOwner ⟨7487,by decide⟩) (atomSpan ⟨7487,by decide⟩) (atomLeft ⟨7487,by decide⟩) (atomRight ⟨7487,by decide⟩) := by
  have hs : atomSpan ⟨7487,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7487,by decide⟩ = (⟨7306453,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7487,by decide⟩ = (⟨1108427581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7487_0_0j0
  · exact n7487_0_0j1
  · exact n7487_0_0j2
  · exact n7487_0_0j3
  · exact n7487_0_0j4
  · exact n7487_0_0j5
  · exact n7487_0_0j6
  · exact n7487_0_0j7
  · exact n7487_0_0j8
  · exact n7487_0_0j9
  · exact n7487_0_0j10

theorem replayPart233 : CoversIndices AtomReplayed 7456 7488 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7456 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7456
  · intro h
    exact atomReplay7457
  · intro h
    exact atomReplay7458
  · intro h
    exact atomReplay7459
  · intro h
    exact atomReplay7460
  · intro h
    exact atomReplay7461
  · intro h
    exact atomReplay7462
  · intro h
    exact atomReplay7463
  · intro h
    exact atomReplay7464
  · intro h
    exact atomReplay7465
  · intro h
    exact atomReplay7466
  · intro h
    exact atomReplay7467
  · intro h
    exact atomReplay7468
  · intro h
    exact atomReplay7469
  · intro h
    exact atomReplay7470
  · intro h
    exact atomReplay7471
  · intro h
    exact atomReplay7472
  · intro h
    exact atomReplay7473
  · intro h
    exact atomReplay7474
  · intro h
    exact atomReplay7475
  · intro h
    exact atomReplay7476
  · intro h
    exact atomReplay7477
  · intro h
    exact atomReplay7478
  · intro h
    exact atomReplay7479
  · intro h
    exact atomReplay7480
  · intro h
    exact atomReplay7481
  · intro h
    exact atomReplay7482
  · intro h
    exact atomReplay7483
  · intro h
    exact atomReplay7484
  · intro h
    exact atomReplay7485
  · intro h
    exact atomReplay7486
  · intro h
    exact atomReplay7487
end Frankl.CertificateFeature
