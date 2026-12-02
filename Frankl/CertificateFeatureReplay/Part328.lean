import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part328
import Frankl.CertificateFeatureReplay.Part326
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10496_0_0j0 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t0
private theorem n10496_0_0j1 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t1
private theorem n10496_0_0j2 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t2
private theorem n10496_0_0j3 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t3
private theorem n10496_0_0j5 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t5
private theorem n10496_0_0j6 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10496_0_0v (fun _ => activeSpan137) n10496_0_0t6
private theorem n10496_0_0j7 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t7
private theorem n10496_0_0j8 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t8
private theorem n10496_0_0j9 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10496_0_0v (by simp) n10496_0_0t9
private theorem n10496_0_0j4 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10496_valid endpointValue10497_valid endpointPass10496_4
private theorem n10496_0_0j10 : SpanFeatureComponent (atomOwner ⟨10496,by decide⟩) 137 (⟨485632477,707788800,by decide,by decide⟩ : ℚ) (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10496_valid endpointValue10497_valid endpointPass10496_10
theorem atomReplay10496 : Numerics.SpanFeatureBounds (atomOwner ⟨10496,by decide⟩) (atomSpan ⟨10496,by decide⟩) (atomLeft ⟨10496,by decide⟩) (atomRight ⟨10496,by decide⟩) := by
  have hs : atomSpan ⟨10496,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10496,by decide⟩ = (⟨485632477,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10496,by decide⟩ = (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10496_0_0j0
  · exact n10496_0_0j1
  · exact n10496_0_0j2
  · exact n10496_0_0j3
  · exact n10496_0_0j4
  · exact n10496_0_0j5
  · exact n10496_0_0j6
  · exact n10496_0_0j7
  · exact n10496_0_0j8
  · exact n10496_0_0j9
  · exact n10496_0_0j10
private theorem n10497_0_0j0 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t0
private theorem n10497_0_0j1 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t1
private theorem n10497_0_0j2 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t2
private theorem n10497_0_0j3 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t3
private theorem n10497_0_0j5 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t5
private theorem n10497_0_0j6 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10497_0_0v (fun _ => activeSpan137) n10497_0_0t6
private theorem n10497_0_0j7 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t7
private theorem n10497_0_0j8 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t8
private theorem n10497_0_0j9 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10497_0_0v (by simp) n10497_0_0t9
private theorem n10497_0_0j4 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10497_valid endpointValue10498_valid endpointPass10497_4
private theorem n10497_0_0j10 : SpanFeatureComponent (atomOwner ⟨10497,by decide⟩) 137 (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10497_valid endpointValue10498_valid endpointPass10497_10
theorem atomReplay10497 : Numerics.SpanFeatureBounds (atomOwner ⟨10497,by decide⟩) (atomSpan ⟨10497,by decide⟩) (atomLeft ⟨10497,by decide⟩) (atomRight ⟨10497,by decide⟩) := by
  have hs : atomSpan ⟨10497,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10497,by decide⟩ = (⟨1151142801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10497,by decide⟩ = (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10497_0_0j0
  · exact n10497_0_0j1
  · exact n10497_0_0j2
  · exact n10497_0_0j3
  · exact n10497_0_0j4
  · exact n10497_0_0j5
  · exact n10497_0_0j6
  · exact n10497_0_0j7
  · exact n10497_0_0j8
  · exact n10497_0_0j9
  · exact n10497_0_0j10
private theorem n10498_0_0j0 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t0
private theorem n10498_0_0j1 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t1
private theorem n10498_0_0j2 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t2
private theorem n10498_0_0j3 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t3
private theorem n10498_0_0j5 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t5
private theorem n10498_0_0j6 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10498_0_0v (fun _ => activeSpan137) n10498_0_0t6
private theorem n10498_0_0j7 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t7
private theorem n10498_0_0j8 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t8
private theorem n10498_0_0j9 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10498_0_0v (by simp) n10498_0_0t9
private theorem n10498_0_0j4 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10498_valid endpointValue10499_valid endpointPass10498_4
private theorem n10498_0_0j10 : SpanFeatureComponent (atomOwner ⟨10498,by decide⟩) 137 (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10498_valid endpointValue10499_valid endpointPass10498_10
theorem atomReplay10498 : Numerics.SpanFeatureBounds (atomOwner ⟨10498,by decide⟩) (atomSpan ⟨10498,by decide⟩) (atomLeft ⟨10498,by decide⟩) (atomRight ⟨10498,by decide⟩) := by
  have hs : atomSpan ⟨10498,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10498,by decide⟩ = (⟨3885154201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10498,by decide⟩ = (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10498_0_0j0
  · exact n10498_0_0j1
  · exact n10498_0_0j2
  · exact n10498_0_0j3
  · exact n10498_0_0j4
  · exact n10498_0_0j5
  · exact n10498_0_0j6
  · exact n10498_0_0j7
  · exact n10498_0_0j8
  · exact n10498_0_0j9
  · exact n10498_0_0j10
private theorem n10499_0_0j0 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t0
private theorem n10499_0_0j1 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t1
private theorem n10499_0_0j2 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t2
private theorem n10499_0_0j3 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t3
private theorem n10499_0_0j5 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t5
private theorem n10499_0_0j6 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10499_0_0v (fun _ => activeSpan137) n10499_0_0t6
private theorem n10499_0_0j7 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t7
private theorem n10499_0_0j8 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t8
private theorem n10499_0_0j9 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10499_0_0v (by simp) n10499_0_0t9
private theorem n10499_0_0j4 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10499_valid endpointValue10500_valid endpointPass10499_4
private theorem n10499_0_0j10 : SpanFeatureComponent (atomOwner ⟨10499,by decide⟩) 137 (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) (⟨281051,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10499_valid endpointValue10500_valid endpointPass10499_10
theorem atomReplay10499 : Numerics.SpanFeatureBounds (atomOwner ⟨10499,by decide⟩) (atomSpan ⟨10499,by decide⟩) (atomLeft ⟨10499,by decide⟩) (atomRight ⟨10499,by decide⟩) := by
  have hs : atomSpan ⟨10499,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10499,by decide⟩ = (⟨6216322493,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10499,by decide⟩ = (⟨281051,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10499_0_0j0
  · exact n10499_0_0j1
  · exact n10499_0_0j2
  · exact n10499_0_0j3
  · exact n10499_0_0j4
  · exact n10499_0_0j5
  · exact n10499_0_0j6
  · exact n10499_0_0j7
  · exact n10499_0_0j8
  · exact n10499_0_0j9
  · exact n10499_0_0j10
private theorem n10500_0_0j0 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t0
private theorem n10500_0_0j1 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t1
private theorem n10500_0_0j2 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t2
private theorem n10500_0_0j3 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t3
private theorem n10500_0_0j5 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t5
private theorem n10500_0_0j6 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10500_0_0v (fun _ => activeSpan137) n10500_0_0t6
private theorem n10500_0_0j7 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t7
private theorem n10500_0_0j8 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t8
private theorem n10500_0_0j9 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10500_0_0v (by simp) n10500_0_0t9
private theorem n10500_0_0j4 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10500_valid endpointValue10501_valid endpointPass10500_4
private theorem n10500_0_0j10 : SpanFeatureComponent (atomOwner ⟨10500,by decide⟩) 137 (⟨281051,409600,by decide,by decide⟩ : ℚ) (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10500_valid endpointValue10501_valid endpointPass10500_10
theorem atomReplay10500 : Numerics.SpanFeatureBounds (atomOwner ⟨10500,by decide⟩) (atomSpan ⟨10500,by decide⟩) (atomLeft ⟨10500,by decide⟩) (atomRight ⟨10500,by decide⟩) := by
  have hs : atomSpan ⟨10500,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10500,by decide⟩ = (⟨281051,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10500,by decide⟩ = (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10500_0_0j0
  · exact n10500_0_0j1
  · exact n10500_0_0j2
  · exact n10500_0_0j3
  · exact n10500_0_0j4
  · exact n10500_0_0j5
  · exact n10500_0_0j6
  · exact n10500_0_0j7
  · exact n10500_0_0j8
  · exact n10500_0_0j9
  · exact n10500_0_0j10
private theorem n10501_0_0j0 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t0
private theorem n10501_0_0j1 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t1
private theorem n10501_0_0j2 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t2
private theorem n10501_0_0j3 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t3
private theorem n10501_0_0j5 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t5
private theorem n10501_0_0j6 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10501_0_0v (fun _ => activeSpan137) n10501_0_0t6
private theorem n10501_0_0j7 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t7
private theorem n10501_0_0j8 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t8
private theorem n10501_0_0j9 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10501_0_0v (by simp) n10501_0_0t9
private theorem n10501_0_0j4 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10501_valid endpointValue10502_valid endpointPass10501_4
private theorem n10501_0_0j10 : SpanFeatureComponent (atomOwner ⟨10501,by decide⟩) 137 (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10501_valid endpointValue10502_valid endpointPass10501_10
theorem atomReplay10501 : Numerics.SpanFeatureBounds (atomOwner ⟨10501,by decide⟩) (atomSpan ⟨10501,by decide⟩) (atomLeft ⟨10501,by decide⟩) (atomRight ⟨10501,by decide⟩) := by
  have hs : atomSpan ⟨10501,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10501,by decide⟩ = (⟨31082372783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10501,by decide⟩ = (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10501_0_0j0
  · exact n10501_0_0j1
  · exact n10501_0_0j2
  · exact n10501_0_0j3
  · exact n10501_0_0j4
  · exact n10501_0_0j5
  · exact n10501_0_0j6
  · exact n10501_0_0j7
  · exact n10501_0_0j8
  · exact n10501_0_0j9
  · exact n10501_0_0j10
private theorem n10502_0_0j0 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t0
private theorem n10502_0_0j1 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t1
private theorem n10502_0_0j2 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t2
private theorem n10502_0_0j3 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t3
private theorem n10502_0_0j5 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t5
private theorem n10502_0_0j6 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10502_0_0v (fun _ => activeSpan137) n10502_0_0t6
private theorem n10502_0_0j7 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t7
private theorem n10502_0_0j8 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t8
private theorem n10502_0_0j9 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10502_0_0v (by simp) n10502_0_0t9
private theorem n10502_0_0j4 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10502_valid endpointValue10503_valid endpointPass10502_4
private theorem n10502_0_0j10 : SpanFeatureComponent (atomOwner ⟨10502,by decide⟩) 137 (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10502_valid endpointValue10503_valid endpointPass10502_10
theorem atomReplay10502 : Numerics.SpanFeatureBounds (atomOwner ⟨10502,by decide⟩) (atomSpan ⟨10502,by decide⟩) (atomLeft ⟨10502,by decide⟩) (atomRight ⟨10502,by decide⟩) := by
  have hs : atomSpan ⟨10502,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10502,by decide⟩ = (⟨3885344279,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10502,by decide⟩ = (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10502_0_0j0
  · exact n10502_0_0j1
  · exact n10502_0_0j2
  · exact n10502_0_0j3
  · exact n10502_0_0j4
  · exact n10502_0_0j5
  · exact n10502_0_0j6
  · exact n10502_0_0j7
  · exact n10502_0_0j8
  · exact n10502_0_0j9
  · exact n10502_0_0j10
private theorem n10503_0_0j0 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t0
private theorem n10503_0_0j1 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t1
private theorem n10503_0_0j2 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t2
private theorem n10503_0_0j3 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t3
private theorem n10503_0_0j5 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t5
private theorem n10503_0_0j6 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10503_0_0v (fun _ => activeSpan137) n10503_0_0t6
private theorem n10503_0_0j7 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t7
private theorem n10503_0_0j8 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t8
private theorem n10503_0_0j9 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10503_0_0v (by simp) n10503_0_0t9
private theorem n10503_0_0j4 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10503_valid endpointValue10504_valid endpointPass10503_4
private theorem n10503_0_0j10 : SpanFeatureComponent (atomOwner ⟨10503,by decide⟩) 137 (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) (⟨97135999,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10503_valid endpointValue10504_valid endpointPass10503_10
theorem atomReplay10503 : Numerics.SpanFeatureBounds (atomOwner ⟨10503,by decide⟩) (atomSpan ⟨10503,by decide⟩) (atomLeft ⟨10503,by decide⟩) (atomRight ⟨10503,by decide⟩) := by
  have hs : atomSpan ⟨10503,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10503,by decide⟩ = (⟨1151227279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10503,by decide⟩ = (⟨97135999,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10503_0_0j0
  · exact n10503_0_0j1
  · exact n10503_0_0j2
  · exact n10503_0_0j3
  · exact n10503_0_0j4
  · exact n10503_0_0j5
  · exact n10503_0_0j6
  · exact n10503_0_0j7
  · exact n10503_0_0j8
  · exact n10503_0_0j9
  · exact n10503_0_0j10
private theorem n10504_0_0j0 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t0
private theorem n10504_0_0j1 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t1
private theorem n10504_0_0j2 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t2
private theorem n10504_0_0j3 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t3
private theorem n10504_0_0j5 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t5
private theorem n10504_0_0j6 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10504_0_0v (fun _ => activeSpan137) n10504_0_0t6
private theorem n10504_0_0j7 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t7
private theorem n10504_0_0j8 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t8
private theorem n10504_0_0j9 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10504_0_0v (by simp) n10504_0_0t9
private theorem n10504_0_0j4 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10504_valid endpointValue10505_valid endpointPass10504_4
private theorem n10504_0_0j10 : SpanFeatureComponent (atomOwner ⟨10504,by decide⟩) 137 (⟨97135999,141557760,by decide,by decide⟩ : ℚ) (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10504_valid endpointValue10505_valid endpointPass10504_10
theorem atomReplay10504 : Numerics.SpanFeatureBounds (atomOwner ⟨10504,by decide⟩) (atomSpan ⟨10504,by decide⟩) (atomLeft ⟨10504,by decide⟩) (atomRight ⟨10504,by decide⟩) := by
  have hs : atomSpan ⟨10504,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10504,by decide⟩ = (⟨97135999,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10504,by decide⟩ = (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10504_0_0j0
  · exact n10504_0_0j1
  · exact n10504_0_0j2
  · exact n10504_0_0j3
  · exact n10504_0_0j4
  · exact n10504_0_0j5
  · exact n10504_0_0j6
  · exact n10504_0_0j7
  · exact n10504_0_0j8
  · exact n10504_0_0j9
  · exact n10504_0_0j10
private theorem n10505_0_0j0 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t0
private theorem n10505_0_0j1 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t1
private theorem n10505_0_0j2 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t2
private theorem n10505_0_0j3 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t3
private theorem n10505_0_0j5 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t5
private theorem n10505_0_0j6 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10505_0_0v (fun _ => activeSpan137) n10505_0_0t6
private theorem n10505_0_0j7 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t7
private theorem n10505_0_0j8 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t8
private theorem n10505_0_0j9 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10505_0_0v (by simp) n10505_0_0t9
private theorem n10505_0_0j4 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10505_valid endpointValue10506_valid endpointPass10505_4
private theorem n10505_0_0j10 : SpanFeatureComponent (atomOwner ⟨10505,by decide⟩) 137 (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) (⟨143908743,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10505_valid endpointValue10506_valid endpointPass10505_10
theorem atomReplay10505 : Numerics.SpanFeatureBounds (atomOwner ⟨10505,by decide⟩) (atomSpan ⟨10505,by decide⟩) (atomLeft ⟨10505,by decide⟩) (atomRight ⟨10505,by decide⟩) := by
  have hs : atomSpan ⟨10505,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10505,by decide⟩ = (⟨31083903667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10505,by decide⟩ = (⟨143908743,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10505_0_0j0
  · exact n10505_0_0j1
  · exact n10505_0_0j2
  · exact n10505_0_0j3
  · exact n10505_0_0j4
  · exact n10505_0_0j5
  · exact n10505_0_0j6
  · exact n10505_0_0j7
  · exact n10505_0_0j8
  · exact n10505_0_0j9
  · exact n10505_0_0j10
private theorem n10506_0_0j0 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t0
private theorem n10506_0_0j1 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t1
private theorem n10506_0_0j2 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t2
private theorem n10506_0_0j3 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t3
private theorem n10506_0_0j5 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t5
private theorem n10506_0_0j6 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10506_0_0v (fun _ => activeSpan137) n10506_0_0t6
private theorem n10506_0_0j7 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t7
private theorem n10506_0_0j8 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t8
private theorem n10506_0_0j9 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10506_0_0v (by simp) n10506_0_0t9
private theorem n10506_0_0j4 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10506_valid endpointValue10507_valid endpointPass10506_4
private theorem n10506_0_0j10 : SpanFeatureComponent (atomOwner ⟨10506,by decide⟩) 137 (⟨143908743,209715200,by decide,by decide⟩ : ℚ) (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10506_valid endpointValue10507_valid endpointPass10506_10
theorem atomReplay10506 : Numerics.SpanFeatureBounds (atomOwner ⟨10506,by decide⟩) (atomSpan ⟨10506,by decide⟩) (atomLeft ⟨10506,by decide⟩) (atomRight ⟨10506,by decide⟩) := by
  have hs : atomSpan ⟨10506,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10506,by decide⟩ = (⟨143908743,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10506,by decide⟩ = (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10506_0_0j0
  · exact n10506_0_0j1
  · exact n10506_0_0j2
  · exact n10506_0_0j3
  · exact n10506_0_0j4
  · exact n10506_0_0j5
  · exact n10506_0_0j6
  · exact n10506_0_0j7
  · exact n10506_0_0j8
  · exact n10506_0_0j9
  · exact n10506_0_0j10
private theorem n10507_0_0j0 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t0
private theorem n10507_0_0j1 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t1
private theorem n10507_0_0j2 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t2
private theorem n10507_0_0j3 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t3
private theorem n10507_0_0j5 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t5
private theorem n10507_0_0j6 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10507_0_0v (fun _ => activeSpan137) n10507_0_0t6
private theorem n10507_0_0j7 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t7
private theorem n10507_0_0j8 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t8
private theorem n10507_0_0j9 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10507_0_0v (by simp) n10507_0_0t9
private theorem n10507_0_0j4 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10507_valid endpointValue10508_valid endpointPass10507_4
private theorem n10507_0_0j10 : SpanFeatureComponent (atomOwner ⟨10507,by decide⟩) 137 (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) (⟨60713009,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10507_valid endpointValue10508_valid endpointPass10507_10
theorem atomReplay10507 : Numerics.SpanFeatureBounds (atomOwner ⟨10507,by decide⟩) (atomSpan ⟨10507,by decide⟩) (atomLeft ⟨10507,by decide⟩) (atomRight ⟨10507,by decide⟩) := by
  have hs : atomSpan ⟨10507,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10507,by decide⟩ = (⟨31084674137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10507,by decide⟩ = (⟨60713009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10507_0_0j0
  · exact n10507_0_0j1
  · exact n10507_0_0j2
  · exact n10507_0_0j3
  · exact n10507_0_0j4
  · exact n10507_0_0j5
  · exact n10507_0_0j6
  · exact n10507_0_0j7
  · exact n10507_0_0j8
  · exact n10507_0_0j9
  · exact n10507_0_0j10
private theorem n10508_0_0j0 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t0
private theorem n10508_0_0j1 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t1
private theorem n10508_0_0j2 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t2
private theorem n10508_0_0j3 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t3
private theorem n10508_0_0j5 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t5
private theorem n10508_0_0j6 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10508_0_0v (fun _ => activeSpan137) n10508_0_0t6
private theorem n10508_0_0j7 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t7
private theorem n10508_0_0j8 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t8
private theorem n10508_0_0j9 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10508_0_0v (by simp) n10508_0_0t9
private theorem n10508_0_0j4 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10508_valid endpointValue10509_valid endpointPass10508_4
private theorem n10508_0_0j10 : SpanFeatureComponent (atomOwner ⟨10508,by decide⟩) 137 (⟨60713009,88473600,by decide,by decide⟩ : ℚ) (⟨230262577,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10508_valid endpointValue10509_valid endpointPass10508_10
theorem atomReplay10508 : Numerics.SpanFeatureBounds (atomOwner ⟨10508,by decide⟩) (atomSpan ⟨10508,by decide⟩) (atomLeft ⟨10508,by decide⟩) (atomRight ⟨10508,by decide⟩) := by
  have hs : atomSpan ⟨10508,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10508,by decide⟩ = (⟨60713009,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10508,by decide⟩ = (⟨230262577,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10508_0_0j0
  · exact n10508_0_0j1
  · exact n10508_0_0j2
  · exact n10508_0_0j3
  · exact n10508_0_0j4
  · exact n10508_0_0j5
  · exact n10508_0_0j6
  · exact n10508_0_0j7
  · exact n10508_0_0j8
  · exact n10508_0_0j9
  · exact n10508_0_0j10
private theorem n10509_0_0j0 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t0
private theorem n10509_0_0j1 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t1
private theorem n10509_0_0j2 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t2
private theorem n10509_0_0j3 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t3
private theorem n10509_0_0j5 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t5
private theorem n10509_0_0j6 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10509_0_0v (fun _ => activeSpan137) n10509_0_0t6
private theorem n10509_0_0j7 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t7
private theorem n10509_0_0j8 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t8
private theorem n10509_0_0j9 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10509_0_0v (by simp) n10509_0_0t9
private theorem n10509_0_0j4 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10509_valid endpointValue10510_valid endpointPass10509_4
private theorem n10509_0_0j10 : SpanFeatureComponent (atomOwner ⟨10509,by decide⟩) 137 (⟨230262577,335544320,by decide,by decide⟩ : ℚ) (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10509_valid endpointValue10510_valid endpointPass10509_10
theorem atomReplay10509 : Numerics.SpanFeatureBounds (atomOwner ⟨10509,by decide⟩) (atomSpan ⟨10509,by decide⟩) (atomLeft ⟨10509,by decide⟩) (atomRight ⟨10509,by decide⟩) := by
  have hs : atomSpan ⟨10509,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10509,by decide⟩ = (⟨230262577,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10509,by decide⟩ = (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10509_0_0j0
  · exact n10509_0_0j1
  · exact n10509_0_0j2
  · exact n10509_0_0j3
  · exact n10509_0_0j4
  · exact n10509_0_0j5
  · exact n10509_0_0j6
  · exact n10509_0_0j7
  · exact n10509_0_0j8
  · exact n10509_0_0j9
  · exact n10509_0_0j10
private theorem n10510_0_0j0 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t0
private theorem n10510_0_0j1 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t1
private theorem n10510_0_0j2 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t2
private theorem n10510_0_0j3 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t3
private theorem n10510_0_0j5 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t5
private theorem n10510_0_0j6 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10510_0_0v (fun _ => activeSpan137) n10510_0_0t6
private theorem n10510_0_0j7 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t7
private theorem n10510_0_0j8 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t8
private theorem n10510_0_0j9 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10510_0_0v (by simp) n10510_0_0t9
private theorem n10510_0_0j4 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10510_valid endpointValue10511_valid endpointPass10510_4
private theorem n10510_0_0j10 : SpanFeatureComponent (atomOwner ⟨10510,by decide⟩) 137 (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10510_valid endpointValue10511_valid endpointPass10510_10
theorem atomReplay10510 : Numerics.SpanFeatureBounds (atomOwner ⟨10510,by decide⟩) (atomSpan ⟨10510,by decide⟩) (atomLeft ⟨10510,by decide⟩) (atomRight ⟨10510,by decide⟩) := by
  have hs : atomSpan ⟨10510,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10510,by decide⟩ = (⟨3885729499,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10510,by decide⟩ = (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10510_0_0j0
  · exact n10510_0_0j1
  · exact n10510_0_0j2
  · exact n10510_0_0j3
  · exact n10510_0_0j4
  · exact n10510_0_0j5
  · exact n10510_0_0j6
  · exact n10510_0_0j7
  · exact n10510_0_0j8
  · exact n10510_0_0j9
  · exact n10510_0_0j10
private theorem n10511_0_0j0 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t0
private theorem n10511_0_0j1 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t1
private theorem n10511_0_0j2 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t2
private theorem n10511_0_0j3 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t3
private theorem n10511_0_0j5 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t5
private theorem n10511_0_0j6 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10511_0_0v (fun _ => activeSpan137) n10511_0_0t6
private theorem n10511_0_0j7 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t7
private theorem n10511_0_0j8 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t8
private theorem n10511_0_0j9 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10511_0_0v (by simp) n10511_0_0t9
private theorem n10511_0_0j4 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10511_valid endpointValue10512_valid endpointPass10511_4
private theorem n10511_0_0j10 : SpanFeatureComponent (atomOwner ⟨10511,by decide⟩) 137 (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) (⟨17989939,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10511_valid endpointValue10512_valid endpointPass10511_10
theorem atomReplay10511 : Numerics.SpanFeatureBounds (atomOwner ⟨10511,by decide⟩) (atomSpan ⟨10511,by decide⟩) (atomLeft ⟨10511,by decide⟩) (atomRight ⟨10511,by decide⟩) := by
  have hs : atomSpan ⟨10511,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10511,by decide⟩ = (⟨31086224893,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10511,by decide⟩ = (⟨17989939,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10511_0_0j0
  · exact n10511_0_0j1
  · exact n10511_0_0j2
  · exact n10511_0_0j3
  · exact n10511_0_0j4
  · exact n10511_0_0j5
  · exact n10511_0_0j6
  · exact n10511_0_0j7
  · exact n10511_0_0j8
  · exact n10511_0_0j9
  · exact n10511_0_0j10
private theorem n10512_0_0j0 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t0
private theorem n10512_0_0j1 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t1
private theorem n10512_0_0j2 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t2
private theorem n10512_0_0j3 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t3
private theorem n10512_0_0j5 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t5
private theorem n10512_0_0j6 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10512_0_0v (fun _ => activeSpan137) n10512_0_0t6
private theorem n10512_0_0j7 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t7
private theorem n10512_0_0j8 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t8
private theorem n10512_0_0j9 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10512_0_0v (by simp) n10512_0_0t9
private theorem n10512_0_0j4 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10512_valid endpointValue10513_valid endpointPass10512_4
private theorem n10512_0_0j10 : SpanFeatureComponent (atomOwner ⟨10512,by decide⟩) 137 (⟨17989939,26214400,by decide,by decide⟩ : ℚ) (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10512_valid endpointValue10513_valid endpointPass10512_10
theorem atomReplay10512 : Numerics.SpanFeatureBounds (atomOwner ⟨10512,by decide⟩) (atomSpan ⟨10512,by decide⟩) (atomLeft ⟨10512,by decide⟩) (atomRight ⟨10512,by decide⟩) := by
  have hs : atomSpan ⟨10512,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10512,by decide⟩ = (⟨17989939,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10512,by decide⟩ = (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10512_0_0j0
  · exact n10512_0_0j1
  · exact n10512_0_0j2
  · exact n10512_0_0j3
  · exact n10512_0_0j4
  · exact n10512_0_0j5
  · exact n10512_0_0j6
  · exact n10512_0_0j7
  · exact n10512_0_0j8
  · exact n10512_0_0j9
  · exact n10512_0_0j10
private theorem n10513_0_0j0 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t0
private theorem n10513_0_0j1 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t1
private theorem n10513_0_0j2 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t2
private theorem n10513_0_0j3 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t3
private theorem n10513_0_0j5 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t5
private theorem n10513_0_0j6 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10513_0_0v (fun _ => activeSpan137) n10513_0_0t6
private theorem n10513_0_0j7 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t7
private theorem n10513_0_0j8 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t8
private theorem n10513_0_0j9 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10513_0_0v (by simp) n10513_0_0t9
private theorem n10513_0_0j4 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10513_valid endpointValue10514_valid endpointPass10513_4
private theorem n10513_0_0j10 : SpanFeatureComponent (atomOwner ⟨10513,by decide⟩) 137 (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10513_valid endpointValue10514_valid endpointPass10513_10
theorem atomReplay10513 : Numerics.SpanFeatureBounds (atomOwner ⟨10513,by decide⟩) (atomSpan ⟨10513,by decide⟩) (atomLeft ⟨10513,by decide⟩) (atomRight ⟨10513,by decide⟩) := by
  have hs : atomSpan ⟨10513,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10513,by decide⟩ = (⟨31087005083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10513,by decide⟩ = (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10513_0_0j0
  · exact n10513_0_0j1
  · exact n10513_0_0j2
  · exact n10513_0_0j3
  · exact n10513_0_0j4
  · exact n10513_0_0j5
  · exact n10513_0_0j6
  · exact n10513_0_0j7
  · exact n10513_0_0j8
  · exact n10513_0_0j9
  · exact n10513_0_0j10
private theorem n10514_0_0j0 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t0
private theorem n10514_0_0j1 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t1
private theorem n10514_0_0j2 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t2
private theorem n10514_0_0j3 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t3
private theorem n10514_0_0j5 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t5
private theorem n10514_0_0j6 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10514_0_0v (fun _ => activeSpan137) n10514_0_0t6
private theorem n10514_0_0j7 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t7
private theorem n10514_0_0j8 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t8
private theorem n10514_0_0j9 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10514_0_0v (by simp) n10514_0_0t9
private theorem n10514_0_0j4 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10514_valid endpointValue10515_valid endpointPass10514_4
private theorem n10514_0_0j10 : SpanFeatureComponent (atomOwner ⟨10514,by decide⟩) 137 (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10514_valid endpointValue10515_valid endpointPass10514_10
theorem atomReplay10514 : Numerics.SpanFeatureBounds (atomOwner ⟨10514,by decide⟩) (atomSpan ⟨10514,by decide⟩) (atomLeft ⟨10514,by decide⟩) (atomRight ⟨10514,by decide⟩) := by
  have hs : atomSpan ⟨10514,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10514,by decide⟩ = (⟨777184909,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10514,by decide⟩ = (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10514_0_0j0
  · exact n10514_0_0j1
  · exact n10514_0_0j2
  · exact n10514_0_0j3
  · exact n10514_0_0j4
  · exact n10514_0_0j5
  · exact n10514_0_0j6
  · exact n10514_0_0j7
  · exact n10514_0_0j8
  · exact n10514_0_0j9
  · exact n10514_0_0j10
private theorem n10515_0_0j0 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t0
private theorem n10515_0_0j1 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t1
private theorem n10515_0_0j2 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t2
private theorem n10515_0_0j3 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t3
private theorem n10515_0_0j5 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t5
private theorem n10515_0_0j6 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10515_0_0v (fun _ => activeSpan137) n10515_0_0t6
private theorem n10515_0_0j7 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t7
private theorem n10515_0_0j8 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t8
private theorem n10515_0_0j9 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10515_0_0v (by simp) n10515_0_0t9
private theorem n10515_0_0j4 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10515_valid endpointValue10516_valid endpointPass10515_4
private theorem n10515_0_0j10 : SpanFeatureComponent (atomOwner ⟨10515,by decide⟩) 137 (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) (⟨1853,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10515_valid endpointValue10516_valid endpointPass10515_10
theorem atomReplay10515 : Numerics.SpanFeatureBounds (atomOwner ⟨10515,by decide⟩) (atomSpan ⟨10515,by decide⟩) (atomLeft ⟨10515,by decide⟩) (atomRight ⟨10515,by decide⟩) := by
  have hs : atomSpan ⟨10515,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10515,by decide⟩ = (⟨1151399571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10515,by decide⟩ = (⟨1853,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10515_0_0j0
  · exact n10515_0_0j1
  · exact n10515_0_0j2
  · exact n10515_0_0j3
  · exact n10515_0_0j4
  · exact n10515_0_0j5
  · exact n10515_0_0j6
  · exact n10515_0_0j7
  · exact n10515_0_0j8
  · exact n10515_0_0j9
  · exact n10515_0_0j10
private theorem n10516_0_0j0 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t0
private theorem n10516_0_0j1 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t1
private theorem n10516_0_0j2 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t2
private theorem n10516_0_0j3 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t3
private theorem n10516_0_0j5 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t5
private theorem n10516_0_0j6 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10516_0_0v (fun _ => activeSpan137) n10516_0_0t6
private theorem n10516_0_0j7 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t7
private theorem n10516_0_0j8 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t8
private theorem n10516_0_0j9 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10516_0_0v (by simp) n10516_0_0t9
private theorem n10516_0_0j4 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10516_valid endpointValue10517_valid endpointPass10516_4
private theorem n10516_0_0j10 : SpanFeatureComponent (atomOwner ⟨10516,by decide⟩) 137 (⟨1853,2700,by decide,by decide⟩ : ℚ) (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10516_valid endpointValue10517_valid endpointPass10516_10
theorem atomReplay10516 : Numerics.SpanFeatureBounds (atomOwner ⟨10516,by decide⟩) (atomSpan ⟨10516,by decide⟩) (atomLeft ⟨10516,by decide⟩) (atomRight ⟨10516,by decide⟩) := by
  have hs : atomSpan ⟨10516,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10516,by decide⟩ = (⟨1853,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10516,by decide⟩ = (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10516_0_0j0
  · exact n10516_0_0j1
  · exact n10516_0_0j2
  · exact n10516_0_0j3
  · exact n10516_0_0j4
  · exact n10516_0_0j5
  · exact n10516_0_0j6
  · exact n10516_0_0j7
  · exact n10516_0_0j8
  · exact n10516_0_0j9
  · exact n10516_0_0j10
private theorem n10517_0_0j0 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t0
private theorem n10517_0_0j1 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t1
private theorem n10517_0_0j2 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t2
private theorem n10517_0_0j3 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t3
private theorem n10517_0_0j5 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t5
private theorem n10517_0_0j6 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10517_0_0v (fun _ => activeSpan137) n10517_0_0t6
private theorem n10517_0_0j7 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t7
private theorem n10517_0_0j8 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t8
private theorem n10517_0_0j9 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10517_0_0v (by simp) n10517_0_0t9
private theorem n10517_0_0j4 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10517_valid endpointValue10518_valid endpointPass10517_4
private theorem n10517_0_0j10 : SpanFeatureComponent (atomOwner ⟨10517,by decide⟩) 137 (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) (⟨143930413,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10517_valid endpointValue10518_valid endpointPass10517_10
theorem atomReplay10517 : Numerics.SpanFeatureBounds (atomOwner ⟨10517,by decide⟩) (atomSpan ⟨10517,by decide⟩) (atomLeft ⟨10517,by decide⟩) (atomRight ⟨10517,by decide⟩) := by
  have hs : atomSpan ⟨10517,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10517,by decide⟩ = (⟨31088574847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10517,by decide⟩ = (⟨143930413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10517_0_0j0
  · exact n10517_0_0j1
  · exact n10517_0_0j2
  · exact n10517_0_0j3
  · exact n10517_0_0j4
  · exact n10517_0_0j5
  · exact n10517_0_0j6
  · exact n10517_0_0j7
  · exact n10517_0_0j8
  · exact n10517_0_0j9
  · exact n10517_0_0j10
private theorem n10518_0_0j0 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t0
private theorem n10518_0_0j1 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t1
private theorem n10518_0_0j2 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t2
private theorem n10518_0_0j3 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t3
private theorem n10518_0_0j5 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t5
private theorem n10518_0_0j6 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10518_0_0v (fun _ => activeSpan137) n10518_0_0t6
private theorem n10518_0_0j7 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t7
private theorem n10518_0_0j8 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t8
private theorem n10518_0_0j9 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10518_0_0v (by simp) n10518_0_0t9
private theorem n10518_0_0j4 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10518_valid endpointValue10519_valid endpointPass10518_4
private theorem n10518_0_0j10 : SpanFeatureComponent (atomOwner ⟨10518,by decide⟩) 137 (⟨143930413,209715200,by decide,by decide⟩ : ℚ) (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10518_valid endpointValue10519_valid endpointPass10518_10
theorem atomReplay10518 : Numerics.SpanFeatureBounds (atomOwner ⟨10518,by decide⟩) (atomSpan ⟨10518,by decide⟩) (atomLeft ⟨10518,by decide⟩) (atomRight ⟨10518,by decide⟩) := by
  have hs : atomSpan ⟨10518,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10518,by decide⟩ = (⟨143930413,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10518,by decide⟩ = (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10518_0_0j0
  · exact n10518_0_0j1
  · exact n10518_0_0j2
  · exact n10518_0_0j3
  · exact n10518_0_0j4
  · exact n10518_0_0j5
  · exact n10518_0_0j6
  · exact n10518_0_0j7
  · exact n10518_0_0j8
  · exact n10518_0_0j9
  · exact n10518_0_0j10
private theorem n10519_0_0j0 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t0
private theorem n10519_0_0j1 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t1
private theorem n10519_0_0j2 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t2
private theorem n10519_0_0j3 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t3
private theorem n10519_0_0j5 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t5
private theorem n10519_0_0j6 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10519_0_0v (fun _ => activeSpan137) n10519_0_0t6
private theorem n10519_0_0j7 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t7
private theorem n10519_0_0j8 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t8
private theorem n10519_0_0j9 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10519_0_0v (by simp) n10519_0_0t9
private theorem n10519_0_0j4 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10519_valid endpointValue10520_valid endpointPass10519_4
private theorem n10519_0_0j10 : SpanFeatureComponent (atomOwner ⟨10519,by decide⟩) 137 (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) (⟨485777503,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10519_valid endpointValue10520_valid endpointPass10519_10
theorem atomReplay10519 : Numerics.SpanFeatureBounds (atomOwner ⟨10519,by decide⟩) (atomSpan ⟨10519,by decide⟩) (atomLeft ⟨10519,by decide⟩) (atomRight ⟨10519,by decide⟩) := by
  have hs : atomSpan ⟨10519,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10519,by decide⟩ = (⟨1243574573,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10519,by decide⟩ = (⟨485777503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10519_0_0j0
  · exact n10519_0_0j1
  · exact n10519_0_0j2
  · exact n10519_0_0j3
  · exact n10519_0_0j4
  · exact n10519_0_0j5
  · exact n10519_0_0j6
  · exact n10519_0_0j7
  · exact n10519_0_0j8
  · exact n10519_0_0j9
  · exact n10519_0_0j10
private theorem n10520_0_0j0 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t0
private theorem n10520_0_0j1 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t1
private theorem n10520_0_0j2 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t2
private theorem n10520_0_0j3 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t3
private theorem n10520_0_0j5 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t5
private theorem n10520_0_0j6 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10520_0_0v (fun _ => activeSpan137) n10520_0_0t6
private theorem n10520_0_0j7 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t7
private theorem n10520_0_0j8 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t8
private theorem n10520_0_0j9 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10520_0_0v (by simp) n10520_0_0t9
private theorem n10520_0_0j4 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10520_valid endpointValue10521_valid endpointPass10520_4
private theorem n10520_0_0j10 : SpanFeatureComponent (atomOwner ⟨10520,by decide⟩) 137 (⟨485777503,707788800,by decide,by decide⟩ : ℚ) (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10520_valid endpointValue10521_valid endpointPass10520_10
theorem atomReplay10520 : Numerics.SpanFeatureBounds (atomOwner ⟨10520,by decide⟩) (atomSpan ⟨10520,by decide⟩) (atomLeft ⟨10520,by decide⟩) (atomRight ⟨10520,by decide⟩) := by
  have hs : atomSpan ⟨10520,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10520,by decide⟩ = (⟨485777503,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10520,by decide⟩ = (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10520_0_0j0
  · exact n10520_0_0j1
  · exact n10520_0_0j2
  · exact n10520_0_0j3
  · exact n10520_0_0j4
  · exact n10520_0_0j5
  · exact n10520_0_0j6
  · exact n10520_0_0j7
  · exact n10520_0_0j8
  · exact n10520_0_0j9
  · exact n10520_0_0j10
private theorem n10521_0_0j0 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t0
private theorem n10521_0_0j1 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t1
private theorem n10521_0_0j2 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t2
private theorem n10521_0_0j3 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t3
private theorem n10521_0_0j5 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t5
private theorem n10521_0_0j6 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10521_0_0v (fun _ => activeSpan137) n10521_0_0t6
private theorem n10521_0_0j7 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t7
private theorem n10521_0_0j8 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t8
private theorem n10521_0_0j9 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10521_0_0v (by simp) n10521_0_0t9
private theorem n10521_0_0j4 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10521_valid endpointValue10522_valid endpointPass10521_4
private theorem n10521_0_0j10 : SpanFeatureComponent (atomOwner ⟨10521,by decide⟩) 137 (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10521_valid endpointValue10522_valid endpointPass10521_10
theorem atomReplay10521 : Numerics.SpanFeatureBounds (atomOwner ⟨10521,by decide⟩) (atomSpan ⟨10521,by decide⟩) (atomLeft ⟨10521,by decide⟩) (atomRight ⟨10521,by decide⟩) := by
  have hs : atomSpan ⟨10521,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10521,by decide⟩ = (⟨1151487289,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10521,by decide⟩ = (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10521_0_0j0
  · exact n10521_0_0j1
  · exact n10521_0_0j2
  · exact n10521_0_0j3
  · exact n10521_0_0j4
  · exact n10521_0_0j5
  · exact n10521_0_0j6
  · exact n10521_0_0j7
  · exact n10521_0_0j8
  · exact n10521_0_0j9
  · exact n10521_0_0j10
private theorem n10522_0_0j0 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t0
private theorem n10522_0_0j1 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t1
private theorem n10522_0_0j2 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t2
private theorem n10522_0_0j3 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t3
private theorem n10522_0_0j5 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t5
private theorem n10522_0_0j6 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10522_0_0v (fun _ => activeSpan137) n10522_0_0t6
private theorem n10522_0_0j7 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t7
private theorem n10522_0_0j8 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t8
private theorem n10522_0_0j9 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10522_0_0v (by simp) n10522_0_0t9
private theorem n10522_0_0j4 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10522_valid endpointValue10523_valid endpointPass10522_4
private theorem n10522_0_0j10 : SpanFeatureComponent (atomOwner ⟨10522,by decide⟩) 137 (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10522_valid endpointValue10523_valid endpointPass10522_10
theorem atomReplay10522 : Numerics.SpanFeatureBounds (atomOwner ⟨10522,by decide⟩) (atomSpan ⟨10522,by decide⟩) (atomLeft ⟨10522,by decide⟩) (atomRight ⟨10522,by decide⟩) := by
  have hs : atomSpan ⟨10522,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10522,by decide⟩ = (⟨3886319269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10522,by decide⟩ = (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10522_0_0j0
  · exact n10522_0_0j1
  · exact n10522_0_0j2
  · exact n10522_0_0j3
  · exact n10522_0_0j4
  · exact n10522_0_0j5
  · exact n10522_0_0j6
  · exact n10522_0_0j7
  · exact n10522_0_0j8
  · exact n10522_0_0j9
  · exact n10522_0_0j10
private theorem n10523_0_0j0 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t0
private theorem n10523_0_0j1 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t1
private theorem n10523_0_0j2 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t2
private theorem n10523_0_0j3 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t3
private theorem n10523_0_0j5 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t5
private theorem n10523_0_0j6 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10523_0_0v (fun _ => activeSpan137) n10523_0_0t6
private theorem n10523_0_0j7 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t7
private theorem n10523_0_0j8 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t8
private theorem n10523_0_0j9 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10523_0_0v (by simp) n10523_0_0t9
private theorem n10523_0_0j4 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10523_valid endpointValue10524_valid endpointPass10523_4
private theorem n10523_0_0j10 : SpanFeatureComponent (atomOwner ⟨10523,by decide⟩) 137 (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) (⟨449817,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10523_valid endpointValue10524_valid endpointPass10523_10
theorem atomReplay10523 : Numerics.SpanFeatureBounds (atomOwner ⟨10523,by decide⟩) (atomSpan ⟨10523,by decide⟩) (atomLeft ⟨10523,by decide⟩) (atomRight ⟨10523,by decide⟩) := by
  have hs : atomSpan ⟨10523,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10523,by decide⟩ = (⟨31090952233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10523,by decide⟩ = (⟨449817,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10523_0_0j0
  · exact n10523_0_0j1
  · exact n10523_0_0j2
  · exact n10523_0_0j3
  · exact n10523_0_0j4
  · exact n10523_0_0j5
  · exact n10523_0_0j6
  · exact n10523_0_0j7
  · exact n10523_0_0j8
  · exact n10523_0_0j9
  · exact n10523_0_0j10
private theorem n10524_0_0j0 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t0
private theorem n10524_0_0j1 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t1
private theorem n10524_0_0j2 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t2
private theorem n10524_0_0j3 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t3
private theorem n10524_0_0j5 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t5
private theorem n10524_0_0j6 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10524_0_0v (fun _ => activeSpan137) n10524_0_0t6
private theorem n10524_0_0j7 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t7
private theorem n10524_0_0j8 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t8
private theorem n10524_0_0j9 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10524_0_0v (by simp) n10524_0_0t9
private theorem n10524_0_0j4 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10524_valid endpointValue10525_valid endpointPass10524_4
private theorem n10524_0_0j10 : SpanFeatureComponent (atomOwner ⟨10524,by decide⟩) 137 (⟨449817,655360,by decide,by decide⟩ : ℚ) (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10524_valid endpointValue10525_valid endpointPass10524_10
theorem atomReplay10524 : Numerics.SpanFeatureBounds (atomOwner ⟨10524,by decide⟩) (atomSpan ⟨10524,by decide⟩) (atomLeft ⟨10524,by decide⟩) (atomRight ⟨10524,by decide⟩) := by
  have hs : atomSpan ⟨10524,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10524,by decide⟩ = (⟨449817,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10524,by decide⟩ = (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10524_0_0j0
  · exact n10524_0_0j1
  · exact n10524_0_0j2
  · exact n10524_0_0j3
  · exact n10524_0_0j4
  · exact n10524_0_0j5
  · exact n10524_0_0j6
  · exact n10524_0_0j7
  · exact n10524_0_0j8
  · exact n10524_0_0j9
  · exact n10524_0_0j10
private theorem n10525_0_0j0 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t0
private theorem n10525_0_0j1 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t1
private theorem n10525_0_0j2 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t2
private theorem n10525_0_0j3 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t3
private theorem n10525_0_0j5 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t5
private theorem n10525_0_0j6 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10525_0_0v (fun _ => activeSpan137) n10525_0_0t6
private theorem n10525_0_0j7 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t7
private theorem n10525_0_0j8 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t8
private theorem n10525_0_0j9 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10525_0_0v (by simp) n10525_0_0t9
private theorem n10525_0_0j4 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10525_valid endpointValue10526_valid endpointPass10525_4
private theorem n10525_0_0j10 : SpanFeatureComponent (atomOwner ⟨10525,by decide⟩) 137 (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10525_valid endpointValue10526_valid endpointPass10525_10
theorem atomReplay10525 : Numerics.SpanFeatureBounds (atomOwner ⟨10525,by decide⟩) (atomSpan ⟨10525,by decide⟩) (atomLeft ⟨10525,by decide⟩) (atomRight ⟨10525,by decide⟩) := by
  have hs : atomSpan ⟨10525,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10525,by decide⟩ = (⟨31091750567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10525,by decide⟩ = (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10525_0_0j0
  · exact n10525_0_0j1
  · exact n10525_0_0j2
  · exact n10525_0_0j3
  · exact n10525_0_0j4
  · exact n10525_0_0j5
  · exact n10525_0_0j6
  · exact n10525_0_0j7
  · exact n10525_0_0j8
  · exact n10525_0_0j9
  · exact n10525_0_0j10
private theorem n10526_0_0j0 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t0
private theorem n10526_0_0j1 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t1
private theorem n10526_0_0j2 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t2
private theorem n10526_0_0j3 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t3
private theorem n10526_0_0j5 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t5
private theorem n10526_0_0j6 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10526_0_0v (fun _ => activeSpan137) n10526_0_0t6
private theorem n10526_0_0j7 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t7
private theorem n10526_0_0j8 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t8
private theorem n10526_0_0j9 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10526_0_0v (by simp) n10526_0_0t9
private theorem n10526_0_0j4 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10526_valid endpointValue10527_valid endpointPass10526_4
private theorem n10526_0_0j10 : SpanFeatureComponent (atomOwner ⟨10526,by decide⟩) 137 (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10526_valid endpointValue10527_valid endpointPass10526_10
theorem atomReplay10526 : Numerics.SpanFeatureBounds (atomOwner ⟨10526,by decide⟩) (atomSpan ⟨10526,by decide⟩) (atomLeft ⟨10526,by decide⟩) (atomRight ⟨10526,by decide⟩) := by
  have hs : atomSpan ⟨10526,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10526,by decide⟩ = (⟨3886518851,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10526,by decide⟩ = (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10526_0_0j0
  · exact n10526_0_0j1
  · exact n10526_0_0j2
  · exact n10526_0_0j3
  · exact n10526_0_0j4
  · exact n10526_0_0j5
  · exact n10526_0_0j6
  · exact n10526_0_0j7
  · exact n10526_0_0j8
  · exact n10526_0_0j9
  · exact n10526_0_0j10
private theorem n10527_0_0j0 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t0
private theorem n10527_0_0j1 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t1
private theorem n10527_0_0j2 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t2
private theorem n10527_0_0j3 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t3
private theorem n10527_0_0j5 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t5
private theorem n10527_0_0j6 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10527_0_0v (fun _ => activeSpan137) n10527_0_0t6
private theorem n10527_0_0j7 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t7
private theorem n10527_0_0j8 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t8
private theorem n10527_0_0j9 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10527_0_0v (by simp) n10527_0_0t9
private theorem n10527_0_0j4 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10527_valid endpointValue10528_valid endpointPass10527_4
private theorem n10527_0_0j10 : SpanFeatureComponent (atomOwner ⟨10527,by decide⟩) 137 (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) (⟨485827397,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10527_valid endpointValue10528_valid endpointPass10527_10
theorem atomReplay10527 : Numerics.SpanFeatureBounds (atomOwner ⟨10527,by decide⟩) (atomSpan ⟨10527,by decide⟩) (atomLeft ⟨10527,by decide⟩) (atomRight ⟨10527,by decide⟩) := by
  have hs : atomSpan ⟨10527,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10527,by decide⟩ = (⟨1151575991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10527,by decide⟩ = (⟨485827397,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10527_0_0j0
  · exact n10527_0_0j1
  · exact n10527_0_0j2
  · exact n10527_0_0j3
  · exact n10527_0_0j4
  · exact n10527_0_0j5
  · exact n10527_0_0j6
  · exact n10527_0_0j7
  · exact n10527_0_0j8
  · exact n10527_0_0j9
  · exact n10527_0_0j10

theorem replayPart328 : CoversIndices AtomReplayed 10496 10528 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10496 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10496
  · intro h
    exact atomReplay10497
  · intro h
    exact atomReplay10498
  · intro h
    exact atomReplay10499
  · intro h
    exact atomReplay10500
  · intro h
    exact atomReplay10501
  · intro h
    exact atomReplay10502
  · intro h
    exact atomReplay10503
  · intro h
    exact atomReplay10504
  · intro h
    exact atomReplay10505
  · intro h
    exact atomReplay10506
  · intro h
    exact atomReplay10507
  · intro h
    exact atomReplay10508
  · intro h
    exact atomReplay10509
  · intro h
    exact atomReplay10510
  · intro h
    exact atomReplay10511
  · intro h
    exact atomReplay10512
  · intro h
    exact atomReplay10513
  · intro h
    exact atomReplay10514
  · intro h
    exact atomReplay10515
  · intro h
    exact atomReplay10516
  · intro h
    exact atomReplay10517
  · intro h
    exact atomReplay10518
  · intro h
    exact atomReplay10519
  · intro h
    exact atomReplay10520
  · intro h
    exact atomReplay10521
  · intro h
    exact atomReplay10522
  · intro h
    exact atomReplay10523
  · intro h
    exact atomReplay10524
  · intro h
    exact atomReplay10525
  · intro h
    exact atomReplay10526
  · intro h
    exact atomReplay10527
end Frankl.CertificateFeature
