import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part353
import Frankl.CertificateFeatureReplay.Part351
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11296_0_0j0 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t0
private theorem n11296_0_0j1 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t1
private theorem n11296_0_0j2 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t2
private theorem n11296_0_0j3 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t3
private theorem n11296_0_0j5 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t5
private theorem n11296_0_0j6 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11296_0_0v (fun _ => activeSpan139) n11296_0_0t6
private theorem n11296_0_0j7 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t7
private theorem n11296_0_0j8 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t8
private theorem n11296_0_0j9 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11296_0_0v (by simp) n11296_0_0t9
private theorem n11296_0_0j4 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11296_valid endpointValue11297_valid endpointPass11296_4
private theorem n11296_0_0j10 : SpanFeatureComponent (atomOwner ⟨11296,by decide⟩) 139 (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11296_valid endpointValue11297_valid endpointPass11296_10
theorem atomReplay11296 : Numerics.SpanFeatureBounds (atomOwner ⟨11296,by decide⟩) (atomSpan ⟨11296,by decide⟩) (atomLeft ⟨11296,by decide⟩) (atomRight ⟨11296,by decide⟩) := by
  have hs : atomSpan ⟨11296,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11296,by decide⟩ = (⟨788170831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11296,by decide⟩ = (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11296_0_0j0
  · exact n11296_0_0j1
  · exact n11296_0_0j2
  · exact n11296_0_0j3
  · exact n11296_0_0j4
  · exact n11296_0_0j5
  · exact n11296_0_0j6
  · exact n11296_0_0j7
  · exact n11296_0_0j8
  · exact n11296_0_0j9
  · exact n11296_0_0j10
private theorem n11297_0_0j0 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t0
private theorem n11297_0_0j1 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t1
private theorem n11297_0_0j2 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t2
private theorem n11297_0_0j3 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t3
private theorem n11297_0_0j5 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t5
private theorem n11297_0_0j6 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11297_0_0v (fun _ => activeSpan139) n11297_0_0t6
private theorem n11297_0_0j7 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t7
private theorem n11297_0_0j8 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t8
private theorem n11297_0_0j9 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11297_0_0v (by simp) n11297_0_0t9
private theorem n11297_0_0j4 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11297_valid endpointValue11298_valid endpointPass11297_4
private theorem n11297_0_0j10 : SpanFeatureComponent (atomOwner ⟨11297,by decide⟩) 139 (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) (⟨492618041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11297_valid endpointValue11298_valid endpointPass11297_10
theorem atomReplay11297 : Numerics.SpanFeatureBounds (atomOwner ⟨11297,by decide⟩) (atomSpan ⟨11297,by decide⟩) (atomLeft ⟨11297,by decide⟩) (atomRight ⟨11297,by decide⟩) := by
  have hs : atomSpan ⟨11297,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11297,by decide⟩ = (⟨1167673831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11297,by decide⟩ = (⟨492618041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11297_0_0j0
  · exact n11297_0_0j1
  · exact n11297_0_0j2
  · exact n11297_0_0j3
  · exact n11297_0_0j4
  · exact n11297_0_0j5
  · exact n11297_0_0j6
  · exact n11297_0_0j7
  · exact n11297_0_0j8
  · exact n11297_0_0j9
  · exact n11297_0_0j10
private theorem n11298_0_0j0 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t0
private theorem n11298_0_0j1 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t1
private theorem n11298_0_0j2 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t2
private theorem n11298_0_0j3 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t3
private theorem n11298_0_0j5 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t5
private theorem n11298_0_0j6 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11298_0_0v (fun _ => activeSpan139) n11298_0_0t6
private theorem n11298_0_0j7 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t7
private theorem n11298_0_0j8 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t8
private theorem n11298_0_0j9 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11298_0_0v (by simp) n11298_0_0t9
private theorem n11298_0_0j4 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11298_valid endpointValue11299_valid endpointPass11298_4
private theorem n11298_0_0j10 : SpanFeatureComponent (atomOwner ⟨11298,by decide⟩) 139 (⟨492618041,707788800,by decide,by decide⟩ : ℚ) (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11298_valid endpointValue11299_valid endpointPass11298_10
theorem atomReplay11298 : Numerics.SpanFeatureBounds (atomOwner ⟨11298,by decide⟩) (atomSpan ⟨11298,by decide⟩) (atomLeft ⟨11298,by decide⟩) (atomRight ⟨11298,by decide⟩) := by
  have hs : atomSpan ⟨11298,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11298,by decide⟩ = (⟨492618041,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11298,by decide⟩ = (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11298_0_0j0
  · exact n11298_0_0j1
  · exact n11298_0_0j2
  · exact n11298_0_0j3
  · exact n11298_0_0j4
  · exact n11298_0_0j5
  · exact n11298_0_0j6
  · exact n11298_0_0j7
  · exact n11298_0_0j8
  · exact n11298_0_0j9
  · exact n11298_0_0j10
private theorem n11299_0_0j0 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t0
private theorem n11299_0_0j1 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t1
private theorem n11299_0_0j2 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t2
private theorem n11299_0_0j3 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t3
private theorem n11299_0_0j5 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t5
private theorem n11299_0_0j6 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11299_0_0v (fun _ => activeSpan139) n11299_0_0t6
private theorem n11299_0_0j7 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t7
private theorem n11299_0_0j8 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t8
private theorem n11299_0_0j9 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11299_0_0v (by simp) n11299_0_0t9
private theorem n11299_0_0j4 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11299_valid endpointValue11300_valid endpointPass11299_4
private theorem n11299_0_0j10 : SpanFeatureComponent (atomOwner ⟨11299,by decide⟩) 139 (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) (⟨145964259,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11299_valid endpointValue11300_valid endpointPass11299_10
theorem atomReplay11299 : Numerics.SpanFeatureBounds (atomOwner ⟨11299,by decide⟩) (atomSpan ⟨11299,by decide⟩) (atomLeft ⟨11299,by decide⟩) (atomRight ⟨11299,by decide⟩) := by
  have hs : atomSpan ⟨11299,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11299,by decide⟩ = (⟨6305583359,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11299,by decide⟩ = (⟨145964259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11299_0_0j0
  · exact n11299_0_0j1
  · exact n11299_0_0j2
  · exact n11299_0_0j3
  · exact n11299_0_0j4
  · exact n11299_0_0j5
  · exact n11299_0_0j6
  · exact n11299_0_0j7
  · exact n11299_0_0j8
  · exact n11299_0_0j9
  · exact n11299_0_0j10
private theorem n11300_0_0j0 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t0
private theorem n11300_0_0j1 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t1
private theorem n11300_0_0j2 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t2
private theorem n11300_0_0j3 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t3
private theorem n11300_0_0j5 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t5
private theorem n11300_0_0j6 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11300_0_0v (fun _ => activeSpan139) n11300_0_0t6
private theorem n11300_0_0j7 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t7
private theorem n11300_0_0j8 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t8
private theorem n11300_0_0j9 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11300_0_0v (by simp) n11300_0_0t9
private theorem n11300_0_0j4 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11300_valid endpointValue11301_valid endpointPass11300_4
private theorem n11300_0_0j10 : SpanFeatureComponent (atomOwner ⟨11300,by decide⟩) 139 (⟨145964259,209715200,by decide,by decide⟩ : ℚ) (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11300_valid endpointValue11301_valid endpointPass11300_10
theorem atomReplay11300 : Numerics.SpanFeatureBounds (atomOwner ⟨11300,by decide⟩) (atomSpan ⟨11300,by decide⟩) (atomLeft ⟨11300,by decide⟩) (atomRight ⟨11300,by decide⟩) := by
  have hs : atomSpan ⟨11300,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11300,by decide⟩ = (⟨145964259,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11300,by decide⟩ = (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11300_0_0j0
  · exact n11300_0_0j1
  · exact n11300_0_0j2
  · exact n11300_0_0j3
  · exact n11300_0_0j4
  · exact n11300_0_0j5
  · exact n11300_0_0j6
  · exact n11300_0_0j7
  · exact n11300_0_0j8
  · exact n11300_0_0j9
  · exact n11300_0_0j10
private theorem n11301_0_0j0 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t0
private theorem n11301_0_0j1 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t1
private theorem n11301_0_0j2 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t2
private theorem n11301_0_0j3 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t3
private theorem n11301_0_0j5 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t5
private theorem n11301_0_0j6 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11301_0_0v (fun _ => activeSpan139) n11301_0_0t6
private theorem n11301_0_0j7 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t7
private theorem n11301_0_0j8 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t8
private theorem n11301_0_0j9 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11301_0_0v (by simp) n11301_0_0t9
private theorem n11301_0_0j4 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11301_valid endpointValue11302_valid endpointPass11301_4
private theorem n11301_0_0j10 : SpanFeatureComponent (atomOwner ⟨11301,by decide⟩) 139 (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) (⟨962189,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11301_valid endpointValue11302_valid endpointPass11301_10
theorem atomReplay11301 : Numerics.SpanFeatureBounds (atomOwner ⟨11301,by decide⟩) (atomSpan ⟨11301,by decide⟩) (atomLeft ⟨11301,by decide⟩) (atomRight ⟨11301,by decide⟩) := by
  have hs : atomSpan ⟨11301,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11301,by decide⟩ = (⟨6305728813,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11301,by decide⟩ = (⟨962189,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11301_0_0j0
  · exact n11301_0_0j1
  · exact n11301_0_0j2
  · exact n11301_0_0j3
  · exact n11301_0_0j4
  · exact n11301_0_0j5
  · exact n11301_0_0j6
  · exact n11301_0_0j7
  · exact n11301_0_0j8
  · exact n11301_0_0j9
  · exact n11301_0_0j10
private theorem n11302_0_0j0 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t0
private theorem n11302_0_0j1 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t1
private theorem n11302_0_0j2 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t2
private theorem n11302_0_0j3 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t3
private theorem n11302_0_0j5 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t5
private theorem n11302_0_0j6 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11302_0_0v (fun _ => activeSpan139) n11302_0_0t6
private theorem n11302_0_0j7 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t7
private theorem n11302_0_0j8 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t8
private theorem n11302_0_0j9 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11302_0_0v (by simp) n11302_0_0t9
private theorem n11302_0_0j4 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11302_valid endpointValue11303_valid endpointPass11302_4
private theorem n11302_0_0j10 : SpanFeatureComponent (atomOwner ⟨11302,by decide⟩) 139 (⟨962189,1382400,by decide,by decide⟩ : ℚ) (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11302_valid endpointValue11303_valid endpointPass11302_10
theorem atomReplay11302 : Numerics.SpanFeatureBounds (atomOwner ⟨11302,by decide⟩) (atomSpan ⟨11302,by decide⟩) (atomLeft ⟨11302,by decide⟩) (atomRight ⟨11302,by decide⟩) := by
  have hs : atomSpan ⟨11302,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11302,by decide⟩ = (⟨962189,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11302,by decide⟩ = (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11302_0_0j0
  · exact n11302_0_0j1
  · exact n11302_0_0j2
  · exact n11302_0_0j3
  · exact n11302_0_0j4
  · exact n11302_0_0j5
  · exact n11302_0_0j6
  · exact n11302_0_0j7
  · exact n11302_0_0j8
  · exact n11302_0_0j9
  · exact n11302_0_0j10
private theorem n11303_0_0j0 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t0
private theorem n11303_0_0j1 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t1
private theorem n11303_0_0j2 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t2
private theorem n11303_0_0j3 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t3
private theorem n11303_0_0j5 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t5
private theorem n11303_0_0j6 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11303_0_0v (fun _ => activeSpan139) n11303_0_0t6
private theorem n11303_0_0j7 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t7
private theorem n11303_0_0j8 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t8
private theorem n11303_0_0j9 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11303_0_0v (by simp) n11303_0_0t9
private theorem n11303_0_0j4 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11303_valid endpointValue11304_valid endpointPass11303_4
private theorem n11303_0_0j10 : SpanFeatureComponent (atomOwner ⟨11303,by decide⟩) 139 (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) (⟨157648711,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11303_valid endpointValue11304_valid endpointPass11303_10
theorem atomReplay11303 : Numerics.SpanFeatureBounds (atomOwner ⟨11303,by decide⟩) (atomSpan ⟨11303,by decide⟩) (atomLeft ⟨11303,by decide⟩) (atomRight ⟨11303,by decide⟩) := by
  have hs : atomSpan ⟨11303,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11303,by decide⟩ = (⟨1167754637,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11303,by decide⟩ = (⟨157648711,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11303_0_0j0
  · exact n11303_0_0j1
  · exact n11303_0_0j2
  · exact n11303_0_0j3
  · exact n11303_0_0j4
  · exact n11303_0_0j5
  · exact n11303_0_0j6
  · exact n11303_0_0j7
  · exact n11303_0_0j8
  · exact n11303_0_0j9
  · exact n11303_0_0j10
private theorem n11304_0_0j0 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t0
private theorem n11304_0_0j1 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t1
private theorem n11304_0_0j2 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t2
private theorem n11304_0_0j3 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t3
private theorem n11304_0_0j5 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t5
private theorem n11304_0_0j6 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11304_0_0v (fun _ => activeSpan139) n11304_0_0t6
private theorem n11304_0_0j7 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t7
private theorem n11304_0_0j8 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t8
private theorem n11304_0_0j9 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11304_0_0v (by simp) n11304_0_0t9
private theorem n11304_0_0j4 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11304_valid endpointValue11305_valid endpointPass11304_4
private theorem n11304_0_0j10 : SpanFeatureComponent (atomOwner ⟨11304,by decide⟩) 139 (⟨157648711,226492416,by decide,by decide⟩ : ℚ) (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11304_valid endpointValue11305_valid endpointPass11304_10
theorem atomReplay11304 : Numerics.SpanFeatureBounds (atomOwner ⟨11304,by decide⟩) (atomSpan ⟨11304,by decide⟩) (atomLeft ⟨11304,by decide⟩) (atomRight ⟨11304,by decide⟩) := by
  have hs : atomSpan ⟨11304,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11304,by decide⟩ = (⟨157648711,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11304,by decide⟩ = (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11304_0_0j0
  · exact n11304_0_0j1
  · exact n11304_0_0j2
  · exact n11304_0_0j3
  · exact n11304_0_0j4
  · exact n11304_0_0j5
  · exact n11304_0_0j6
  · exact n11304_0_0j7
  · exact n11304_0_0j8
  · exact n11304_0_0j9
  · exact n11304_0_0j10
private theorem n11305_0_0j0 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t0
private theorem n11305_0_0j1 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t1
private theorem n11305_0_0j2 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t2
private theorem n11305_0_0j3 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t3
private theorem n11305_0_0j5 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t5
private theorem n11305_0_0j6 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11305_0_0v (fun _ => activeSpan139) n11305_0_0t6
private theorem n11305_0_0j7 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t7
private theorem n11305_0_0j8 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t8
private theorem n11305_0_0j9 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11305_0_0v (by simp) n11305_0_0t9
private theorem n11305_0_0j4 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11305_valid endpointValue11306_valid endpointPass11305_4
private theorem n11305_0_0j10 : SpanFeatureComponent (atomOwner ⟨11305,by decide⟩) 139 (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) (⟨3649361,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11305_valid endpointValue11306_valid endpointPass11305_10
theorem atomReplay11305 : Numerics.SpanFeatureBounds (atomOwner ⟨11305,by decide⟩) (atomSpan ⟨11305,by decide⟩) (atomLeft ⟨11305,by decide⟩) (atomRight ⟨11305,by decide⟩) := by
  have hs : atomSpan ⟨11305,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11305,by decide⟩ = (⟨31530110149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11305,by decide⟩ = (⟨3649361,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11305_0_0j0
  · exact n11305_0_0j1
  · exact n11305_0_0j2
  · exact n11305_0_0j3
  · exact n11305_0_0j4
  · exact n11305_0_0j5
  · exact n11305_0_0j6
  · exact n11305_0_0j7
  · exact n11305_0_0j8
  · exact n11305_0_0j9
  · exact n11305_0_0j10
private theorem n11306_0_0j0 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t0
private theorem n11306_0_0j1 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t1
private theorem n11306_0_0j2 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t2
private theorem n11306_0_0j3 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t3
private theorem n11306_0_0j5 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t5
private theorem n11306_0_0j6 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11306_0_0v (fun _ => activeSpan139) n11306_0_0t6
private theorem n11306_0_0j7 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t7
private theorem n11306_0_0j8 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t8
private theorem n11306_0_0j9 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11306_0_0v (by simp) n11306_0_0t9
private theorem n11306_0_0j4 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11306_valid endpointValue11307_valid endpointPass11306_4
private theorem n11306_0_0j10 : SpanFeatureComponent (atomOwner ⟨11306,by decide⟩) 139 (⟨3649361,5242880,by decide,by decide⟩ : ℚ) (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11306_valid endpointValue11307_valid endpointPass11306_10
theorem atomReplay11306 : Numerics.SpanFeatureBounds (atomOwner ⟨11306,by decide⟩) (atomSpan ⟨11306,by decide⟩) (atomLeft ⟨11306,by decide⟩) (atomRight ⟨11306,by decide⟩) := by
  have hs : atomSpan ⟨11306,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11306,by decide⟩ = (⟨3649361,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11306,by decide⟩ = (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11306_0_0j0
  · exact n11306_0_0j1
  · exact n11306_0_0j2
  · exact n11306_0_0j3
  · exact n11306_0_0j4
  · exact n11306_0_0j5
  · exact n11306_0_0j6
  · exact n11306_0_0j7
  · exact n11306_0_0j8
  · exact n11306_0_0j9
  · exact n11306_0_0j10
private theorem n11307_0_0j0 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t0
private theorem n11307_0_0j1 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t1
private theorem n11307_0_0j2 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t2
private theorem n11307_0_0j3 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t3
private theorem n11307_0_0j5 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t5
private theorem n11307_0_0j6 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11307_0_0v (fun _ => activeSpan139) n11307_0_0t6
private theorem n11307_0_0j7 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t7
private theorem n11307_0_0j8 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t8
private theorem n11307_0_0j9 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11307_0_0v (by simp) n11307_0_0t9
private theorem n11307_0_0j4 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11307_valid endpointValue11308_valid endpointPass11307_4
private theorem n11307_0_0j10 : SpanFeatureComponent (atomOwner ⟨11307,by decide⟩) 139 (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11307_valid endpointValue11308_valid endpointPass11307_10
theorem atomReplay11307 : Numerics.SpanFeatureBounds (atomOwner ⟨11307,by decide⟩) (atomSpan ⟨11307,by decide⟩) (atomLeft ⟨11307,by decide⟩) (atomRight ⟨11307,by decide⟩) := by
  have hs : atomSpan ⟨11307,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11307,by decide⟩ = (⟨31530848867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11307,by decide⟩ = (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11307_0_0j0
  · exact n11307_0_0j1
  · exact n11307_0_0j2
  · exact n11307_0_0j3
  · exact n11307_0_0j4
  · exact n11307_0_0j5
  · exact n11307_0_0j6
  · exact n11307_0_0j7
  · exact n11307_0_0j8
  · exact n11307_0_0j9
  · exact n11307_0_0j10
private theorem n11308_0_0j0 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t0
private theorem n11308_0_0j1 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t1
private theorem n11308_0_0j2 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t2
private theorem n11308_0_0j3 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t3
private theorem n11308_0_0j5 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t5
private theorem n11308_0_0j6 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11308_0_0v (fun _ => activeSpan139) n11308_0_0t6
private theorem n11308_0_0j7 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t7
private theorem n11308_0_0j8 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t8
private theorem n11308_0_0j9 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11308_0_0v (by simp) n11308_0_0t9
private theorem n11308_0_0j4 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11308_valid endpointValue11309_valid endpointPass11308_4
private theorem n11308_0_0j10 : SpanFeatureComponent (atomOwner ⟨11308,by decide⟩) 139 (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) (⟨233567343,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11308_valid endpointValue11309_valid endpointPass11308_10
theorem atomReplay11308 : Numerics.SpanFeatureBounds (atomOwner ⟨11308,by decide⟩) (atomSpan ⟨11308,by decide⟩) (atomLeft ⟨11308,by decide⟩) (atomRight ⟨11308,by decide⟩) := by
  have hs : atomSpan ⟨11308,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11308,by decide⟩ = (⟨3941402453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11308,by decide⟩ = (⟨233567343,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11308_0_0j0
  · exact n11308_0_0j1
  · exact n11308_0_0j2
  · exact n11308_0_0j3
  · exact n11308_0_0j4
  · exact n11308_0_0j5
  · exact n11308_0_0j6
  · exact n11308_0_0j7
  · exact n11308_0_0j8
  · exact n11308_0_0j9
  · exact n11308_0_0j10
private theorem n11309_0_0j0 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t0
private theorem n11309_0_0j1 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t1
private theorem n11309_0_0j2 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t2
private theorem n11309_0_0j3 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t3
private theorem n11309_0_0j5 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t5
private theorem n11309_0_0j6 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11309_0_0v (fun _ => activeSpan139) n11309_0_0t6
private theorem n11309_0_0j7 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t7
private theorem n11309_0_0j8 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t8
private theorem n11309_0_0j9 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11309_0_0v (by simp) n11309_0_0t9
private theorem n11309_0_0j4 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11309_valid endpointValue11310_valid endpointPass11309_4
private theorem n11309_0_0j10 : SpanFeatureComponent (atomOwner ⟨11309,by decide⟩) 139 (⟨233567343,335544320,by decide,by decide⟩ : ℚ) (⟨61585867,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11309_valid endpointValue11310_valid endpointPass11309_10
theorem atomReplay11309 : Numerics.SpanFeatureBounds (atomOwner ⟨11309,by decide⟩) (atomSpan ⟨11309,by decide⟩) (atomLeft ⟨11309,by decide⟩) (atomRight ⟨11309,by decide⟩) := by
  have hs : atomSpan ⟨11309,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11309,by decide⟩ = (⟨233567343,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11309,by decide⟩ = (⟨61585867,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11309_0_0j0
  · exact n11309_0_0j1
  · exact n11309_0_0j2
  · exact n11309_0_0j3
  · exact n11309_0_0j4
  · exact n11309_0_0j5
  · exact n11309_0_0j6
  · exact n11309_0_0j7
  · exact n11309_0_0j8
  · exact n11309_0_0j9
  · exact n11309_0_0j10
private theorem n11310_0_0j0 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t0
private theorem n11310_0_0j1 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t1
private theorem n11310_0_0j2 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t2
private theorem n11310_0_0j3 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t3
private theorem n11310_0_0j5 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t5
private theorem n11310_0_0j6 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11310_0_0v (fun _ => activeSpan139) n11310_0_0t6
private theorem n11310_0_0j7 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t7
private theorem n11310_0_0j8 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t8
private theorem n11310_0_0j9 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11310_0_0v (by simp) n11310_0_0t9
private theorem n11310_0_0j4 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11310_valid endpointValue11311_valid endpointPass11310_4
private theorem n11310_0_0j10 : SpanFeatureComponent (atomOwner ⟨11310,by decide⟩) 139 (⟨61585867,88473600,by decide,by decide⟩ : ℚ) (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11310_valid endpointValue11311_valid endpointPass11310_10
theorem atomReplay11310 : Numerics.SpanFeatureBounds (atomOwner ⟨11310,by decide⟩) (atomSpan ⟨11310,by decide⟩) (atomLeft ⟨11310,by decide⟩) (atomRight ⟨11310,by decide⟩) := by
  have hs : atomSpan ⟨11310,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11310,by decide⟩ = (⟨61585867,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11310,by decide⟩ = (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11310_0_0j0
  · exact n11310_0_0j1
  · exact n11310_0_0j2
  · exact n11310_0_0j3
  · exact n11310_0_0j4
  · exact n11310_0_0j5
  · exact n11310_0_0j6
  · exact n11310_0_0j7
  · exact n11310_0_0j8
  · exact n11310_0_0j9
  · exact n11310_0_0j10
private theorem n11311_0_0j0 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t0
private theorem n11311_0_0j1 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t1
private theorem n11311_0_0j2 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t2
private theorem n11311_0_0j3 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t3
private theorem n11311_0_0j5 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t5
private theorem n11311_0_0j6 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11311_0_0v (fun _ => activeSpan139) n11311_0_0t6
private theorem n11311_0_0j7 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t7
private theorem n11311_0_0j8 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t8
private theorem n11311_0_0j9 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11311_0_0v (by simp) n11311_0_0t9
private theorem n11311_0_0j4 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11311_valid endpointValue11312_valid endpointPass11311_4
private theorem n11311_0_0j10 : SpanFeatureComponent (atomOwner ⟨11311,by decide⟩) 139 (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) (⟨145984777,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11311_valid endpointValue11312_valid endpointPass11311_10
theorem atomReplay11311 : Numerics.SpanFeatureBounds (atomOwner ⟨11311,by decide⟩) (atomSpan ⟨11311,by decide⟩) (atomLeft ⟨11311,by decide⟩) (atomRight ⟨11311,by decide⟩) := by
  have hs : atomSpan ⟨11311,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11311,by decide⟩ = (⟨6306467483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11311,by decide⟩ = (⟨145984777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11311_0_0j0
  · exact n11311_0_0j1
  · exact n11311_0_0j2
  · exact n11311_0_0j3
  · exact n11311_0_0j4
  · exact n11311_0_0j5
  · exact n11311_0_0j6
  · exact n11311_0_0j7
  · exact n11311_0_0j8
  · exact n11311_0_0j9
  · exact n11311_0_0j10
private theorem n11312_0_0j0 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t0
private theorem n11312_0_0j1 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t1
private theorem n11312_0_0j2 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t2
private theorem n11312_0_0j3 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t3
private theorem n11312_0_0j5 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t5
private theorem n11312_0_0j6 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11312_0_0v (fun _ => activeSpan139) n11312_0_0t6
private theorem n11312_0_0j7 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t7
private theorem n11312_0_0j8 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t8
private theorem n11312_0_0j9 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11312_0_0v (by simp) n11312_0_0t9
private theorem n11312_0_0j4 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11312_valid endpointValue11313_valid endpointPass11312_4
private theorem n11312_0_0j10 : SpanFeatureComponent (atomOwner ⟨11312,by decide⟩) 139 (⟨145984777,209715200,by decide,by decide⟩ : ℚ) (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11312_valid endpointValue11313_valid endpointPass11312_10
theorem atomReplay11312 : Numerics.SpanFeatureBounds (atomOwner ⟨11312,by decide⟩) (atomSpan ⟨11312,by decide⟩) (atomLeft ⟨11312,by decide⟩) (atomRight ⟨11312,by decide⟩) := by
  have hs : atomSpan ⟨11312,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11312,by decide⟩ = (⟨145984777,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11312,by decide⟩ = (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11312_0_0j0
  · exact n11312_0_0j1
  · exact n11312_0_0j2
  · exact n11312_0_0j3
  · exact n11312_0_0j4
  · exact n11312_0_0j5
  · exact n11312_0_0j6
  · exact n11312_0_0j7
  · exact n11312_0_0j8
  · exact n11312_0_0j9
  · exact n11312_0_0j10
private theorem n11313_0_0j0 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t0
private theorem n11313_0_0j1 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t1
private theorem n11313_0_0j2 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t2
private theorem n11313_0_0j3 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t3
private theorem n11313_0_0j5 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t5
private theorem n11313_0_0j6 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11313_0_0v (fun _ => activeSpan139) n11313_0_0t6
private theorem n11313_0_0j7 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t7
private theorem n11313_0_0j8 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t8
private theorem n11313_0_0j9 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11313_0_0v (by simp) n11313_0_0t9
private theorem n11313_0_0j4 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11313_valid endpointValue11314_valid endpointPass11313_4
private theorem n11313_0_0j10 : SpanFeatureComponent (atomOwner ⟨11313,by decide⟩) 139 (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) (⟨98542073,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11313_valid endpointValue11314_valid endpointPass11313_10
theorem atomReplay11313 : Numerics.SpanFeatureBounds (atomOwner ⟨11313,by decide⟩) (atomSpan ⟨11313,by decide⟩) (atomLeft ⟨11313,by decide⟩) (atomRight ⟨11313,by decide⟩) := by
  have hs : atomSpan ⟨11313,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11313,by decide⟩ = (⟨31533087149,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11313,by decide⟩ = (⟨98542073,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11313_0_0j0
  · exact n11313_0_0j1
  · exact n11313_0_0j2
  · exact n11313_0_0j3
  · exact n11313_0_0j4
  · exact n11313_0_0j5
  · exact n11313_0_0j6
  · exact n11313_0_0j7
  · exact n11313_0_0j8
  · exact n11313_0_0j9
  · exact n11313_0_0j10
private theorem n11314_0_0j0 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t0
private theorem n11314_0_0j1 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t1
private theorem n11314_0_0j2 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t2
private theorem n11314_0_0j3 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t3
private theorem n11314_0_0j5 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t5
private theorem n11314_0_0j6 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11314_0_0v (fun _ => activeSpan139) n11314_0_0t6
private theorem n11314_0_0j7 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t7
private theorem n11314_0_0j8 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t8
private theorem n11314_0_0j9 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11314_0_0v (by simp) n11314_0_0t9
private theorem n11314_0_0j4 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11314_valid endpointValue11315_valid endpointPass11314_4
private theorem n11314_0_0j10 : SpanFeatureComponent (atomOwner ⟨11314,by decide⟩) 139 (⟨98542073,141557760,by decide,by decide⟩ : ℚ) (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11314_valid endpointValue11315_valid endpointPass11314_10
theorem atomReplay11314 : Numerics.SpanFeatureBounds (atomOwner ⟨11314,by decide⟩) (atomSpan ⟨11314,by decide⟩) (atomLeft ⟨11314,by decide⟩) (atomRight ⟨11314,by decide⟩) := by
  have hs : atomSpan ⟨11314,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11314,by decide⟩ = (⟨98542073,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11314,by decide⟩ = (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11314_0_0j0
  · exact n11314_0_0j1
  · exact n11314_0_0j2
  · exact n11314_0_0j3
  · exact n11314_0_0j4
  · exact n11314_0_0j5
  · exact n11314_0_0j6
  · exact n11314_0_0j7
  · exact n11314_0_0j8
  · exact n11314_0_0j9
  · exact n11314_0_0j10
private theorem n11315_0_0j0 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t0
private theorem n11315_0_0j1 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t1
private theorem n11315_0_0j2 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t2
private theorem n11315_0_0j3 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t3
private theorem n11315_0_0j5 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t5
private theorem n11315_0_0j6 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11315_0_0v (fun _ => activeSpan139) n11315_0_0t6
private theorem n11315_0_0j7 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t7
private theorem n11315_0_0j8 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t8
private theorem n11315_0_0j9 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11315_0_0v (by simp) n11315_0_0t9
private theorem n11315_0_0j4 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11315_valid endpointValue11316_valid endpointPass11315_4
private theorem n11315_0_0j10 : SpanFeatureComponent (atomOwner ⟨11315,by decide⟩) 139 (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11315_valid endpointValue11316_valid endpointPass11315_10
theorem atomReplay11315 : Numerics.SpanFeatureBounds (atomOwner ⟨11315,by decide⟩) (atomSpan ⟨11315,by decide⟩) (atomLeft ⟨11315,by decide⟩) (atomRight ⟨11315,by decide⟩) := by
  have hs : atomSpan ⟨11315,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11315,by decide⟩ = (⟨1167920017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11315,by decide⟩ = (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11315_0_0j0
  · exact n11315_0_0j1
  · exact n11315_0_0j2
  · exact n11315_0_0j3
  · exact n11315_0_0j4
  · exact n11315_0_0j5
  · exact n11315_0_0j6
  · exact n11315_0_0j7
  · exact n11315_0_0j8
  · exact n11315_0_0j9
  · exact n11315_0_0j10
private theorem n11316_0_0j0 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t0
private theorem n11316_0_0j1 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t1
private theorem n11316_0_0j2 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t2
private theorem n11316_0_0j3 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t3
private theorem n11316_0_0j5 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t5
private theorem n11316_0_0j6 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11316_0_0v (fun _ => activeSpan139) n11316_0_0t6
private theorem n11316_0_0j7 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t7
private theorem n11316_0_0j8 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t8
private theorem n11316_0_0j9 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11316_0_0v (by simp) n11316_0_0t9
private theorem n11316_0_0j4 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11316_valid endpointValue11317_valid endpointPass11316_4
private theorem n11316_0_0j10 : SpanFeatureComponent (atomOwner ⟨11316,by decide⟩) 139 (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11316_valid endpointValue11317_valid endpointPass11316_10
theorem atomReplay11316 : Numerics.SpanFeatureBounds (atomOwner ⟨11316,by decide⟩) (atomSpan ⟨11316,by decide⟩) (atomLeft ⟨11316,by decide⟩) (atomRight ⟨11316,by decide⟩) := by
  have hs : atomSpan ⟨11316,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11316,by decide⟩ = (⟨788355461,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11316,by decide⟩ = (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11316_0_0j0
  · exact n11316_0_0j1
  · exact n11316_0_0j2
  · exact n11316_0_0j3
  · exact n11316_0_0j4
  · exact n11316_0_0j5
  · exact n11316_0_0j6
  · exact n11316_0_0j7
  · exact n11316_0_0j8
  · exact n11316_0_0j9
  · exact n11316_0_0j10
private theorem n11317_0_0j0 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t0
private theorem n11317_0_0j1 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t1
private theorem n11317_0_0j2 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t2
private theorem n11317_0_0j3 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t3
private theorem n11317_0_0j5 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t5
private theorem n11317_0_0j6 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11317_0_0v (fun _ => activeSpan139) n11317_0_0t6
private theorem n11317_0_0j7 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t7
private theorem n11317_0_0j8 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t8
private theorem n11317_0_0j9 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11317_0_0v (by simp) n11317_0_0t9
private theorem n11317_0_0j4 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11317_valid endpointValue11318_valid endpointPass11317_4
private theorem n11317_0_0j10 : SpanFeatureComponent (atomOwner ⟨11317,by decide⟩) 139 (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) (⟨285147,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11317_valid endpointValue11318_valid endpointPass11317_10
theorem atomReplay11317 : Numerics.SpanFeatureBounds (atomOwner ⟨11317,by decide⟩) (atomSpan ⟨11317,by decide⟩) (atomLeft ⟨11317,by decide⟩) (atomRight ⟨11317,by decide⟩) := by
  have hs : atomSpan ⟨11317,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11317,by decide⟩ = (⟨31534597297,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11317,by decide⟩ = (⟨285147,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11317_0_0j0
  · exact n11317_0_0j1
  · exact n11317_0_0j2
  · exact n11317_0_0j3
  · exact n11317_0_0j4
  · exact n11317_0_0j5
  · exact n11317_0_0j6
  · exact n11317_0_0j7
  · exact n11317_0_0j8
  · exact n11317_0_0j9
  · exact n11317_0_0j10
private theorem n11318_0_0j0 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t0
private theorem n11318_0_0j1 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t1
private theorem n11318_0_0j2 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t2
private theorem n11318_0_0j3 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t3
private theorem n11318_0_0j5 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t5
private theorem n11318_0_0j6 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11318_0_0v (fun _ => activeSpan139) n11318_0_0t6
private theorem n11318_0_0j7 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t7
private theorem n11318_0_0j8 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t8
private theorem n11318_0_0j9 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11318_0_0v (by simp) n11318_0_0t9
private theorem n11318_0_0j4 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11318_valid endpointValue11319_valid endpointPass11318_4
private theorem n11318_0_0j10 : SpanFeatureComponent (atomOwner ⟨11318,by decide⟩) 139 (⟨285147,409600,by decide,by decide⟩ : ℚ) (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11318_valid endpointValue11319_valid endpointPass11318_10
theorem atomReplay11318 : Numerics.SpanFeatureBounds (atomOwner ⟨11318,by decide⟩) (atomSpan ⟨11318,by decide⟩) (atomLeft ⟨11318,by decide⟩) (atomRight ⟨11318,by decide⟩) := by
  have hs : atomSpan ⟨11318,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11318,by decide⟩ = (⟨285147,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11318,by decide⟩ = (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11318_0_0j0
  · exact n11318_0_0j1
  · exact n11318_0_0j2
  · exact n11318_0_0j3
  · exact n11318_0_0j4
  · exact n11318_0_0j5
  · exact n11318_0_0j6
  · exact n11318_0_0j7
  · exact n11318_0_0j8
  · exact n11318_0_0j9
  · exact n11318_0_0j10
private theorem n11319_0_0j0 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t0
private theorem n11319_0_0j1 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t1
private theorem n11319_0_0j2 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t2
private theorem n11319_0_0j3 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t3
private theorem n11319_0_0j5 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t5
private theorem n11319_0_0j6 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11319_0_0v (fun _ => activeSpan139) n11319_0_0t6
private theorem n11319_0_0j7 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t7
private theorem n11319_0_0j8 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t8
private theorem n11319_0_0j9 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11319_0_0v (by simp) n11319_0_0t9
private theorem n11319_0_0j4 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11319_valid endpointValue11320_valid endpointPass11319_4
private theorem n11319_0_0j10 : SpanFeatureComponent (atomOwner ⟨11319,by decide⟩) 139 (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11319_valid endpointValue11320_valid endpointPass11319_10
theorem atomReplay11319 : Numerics.SpanFeatureBounds (atomOwner ⟨11319,by decide⟩) (atomSpan ⟨11319,by decide⟩) (atomLeft ⟨11319,by decide⟩) (atomRight ⟨11319,by decide⟩) := by
  have hs : atomSpan ⟨11319,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11319,by decide⟩ = (⟨6307071523,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11319,by decide⟩ = (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11319_0_0j0
  · exact n11319_0_0j1
  · exact n11319_0_0j2
  · exact n11319_0_0j3
  · exact n11319_0_0j4
  · exact n11319_0_0j5
  · exact n11319_0_0j6
  · exact n11319_0_0j7
  · exact n11319_0_0j8
  · exact n11319_0_0j9
  · exact n11319_0_0j10
private theorem n11320_0_0j0 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t0
private theorem n11320_0_0j1 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t1
private theorem n11320_0_0j2 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t2
private theorem n11320_0_0j3 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t3
private theorem n11320_0_0j5 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t5
private theorem n11320_0_0j6 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11320_0_0v (fun _ => activeSpan139) n11320_0_0t6
private theorem n11320_0_0j7 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t7
private theorem n11320_0_0j8 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t8
private theorem n11320_0_0j9 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11320_0_0v (by simp) n11320_0_0t9
private theorem n11320_0_0j4 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11320_valid endpointValue11321_valid endpointPass11320_4
private theorem n11320_0_0j10 : SpanFeatureComponent (atomOwner ⟨11320,by decide⟩) 139 (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) (⟨233600899,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11320_valid endpointValue11321_valid endpointPass11320_10
theorem atomReplay11320 : Numerics.SpanFeatureBounds (atomOwner ⟨11320,by decide⟩) (atomSpan ⟨11320,by decide⟩) (atomLeft ⟨11320,by decide⟩) (atomRight ⟨11320,by decide⟩) := by
  have hs : atomSpan ⟨11320,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11320,by decide⟩ = (⟨3941967383,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11320,by decide⟩ = (⟨233600899,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11320_0_0j0
  · exact n11320_0_0j1
  · exact n11320_0_0j2
  · exact n11320_0_0j3
  · exact n11320_0_0j4
  · exact n11320_0_0j5
  · exact n11320_0_0j6
  · exact n11320_0_0j7
  · exact n11320_0_0j8
  · exact n11320_0_0j9
  · exact n11320_0_0j10
private theorem n11321_0_0j0 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t0
private theorem n11321_0_0j1 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t1
private theorem n11321_0_0j2 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t2
private theorem n11321_0_0j3 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t3
private theorem n11321_0_0j5 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t5
private theorem n11321_0_0j6 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11321_0_0v (fun _ => activeSpan139) n11321_0_0t6
private theorem n11321_0_0j7 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t7
private theorem n11321_0_0j8 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t8
private theorem n11321_0_0j9 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11321_0_0v (by simp) n11321_0_0t9
private theorem n11321_0_0j4 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11321_valid endpointValue11322_valid endpointPass11321_4
private theorem n11321_0_0j10 : SpanFeatureComponent (atomOwner ⟨11321,by decide⟩) 139 (⟨233600899,335544320,by decide,by decide⟩ : ℚ) (⟨492757883,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11321_valid endpointValue11322_valid endpointPass11321_10
theorem atomReplay11321 : Numerics.SpanFeatureBounds (atomOwner ⟨11321,by decide⟩) (atomSpan ⟨11321,by decide⟩) (atomLeft ⟨11321,by decide⟩) (atomRight ⟨11321,by decide⟩) := by
  have hs : atomSpan ⟨11321,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11321,by decide⟩ = (⟨233600899,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11321,by decide⟩ = (⟨492757883,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11321_0_0j0
  · exact n11321_0_0j1
  · exact n11321_0_0j2
  · exact n11321_0_0j3
  · exact n11321_0_0j4
  · exact n11321_0_0j5
  · exact n11321_0_0j6
  · exact n11321_0_0j7
  · exact n11321_0_0j8
  · exact n11321_0_0j9
  · exact n11321_0_0j10
private theorem n11322_0_0j0 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t0
private theorem n11322_0_0j1 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t1
private theorem n11322_0_0j2 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t2
private theorem n11322_0_0j3 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t3
private theorem n11322_0_0j5 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t5
private theorem n11322_0_0j6 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11322_0_0v (fun _ => activeSpan139) n11322_0_0t6
private theorem n11322_0_0j7 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t7
private theorem n11322_0_0j8 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t8
private theorem n11322_0_0j9 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11322_0_0v (by simp) n11322_0_0t9
private theorem n11322_0_0j4 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11322_valid endpointValue11323_valid endpointPass11322_4
private theorem n11322_0_0j10 : SpanFeatureComponent (atomOwner ⟨11322,by decide⟩) 139 (⟨492757883,707788800,by decide,by decide⟩ : ℚ) (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11322_valid endpointValue11323_valid endpointPass11322_10
theorem atomReplay11322 : Numerics.SpanFeatureBounds (atomOwner ⟨11322,by decide⟩) (atomSpan ⟨11322,by decide⟩) (atomLeft ⟨11322,by decide⟩) (atomRight ⟨11322,by decide⟩) := by
  have hs : atomSpan ⟨11322,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11322,by decide⟩ = (⟨492757883,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11322,by decide⟩ = (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11322_0_0j0
  · exact n11322_0_0j1
  · exact n11322_0_0j2
  · exact n11322_0_0j3
  · exact n11322_0_0j4
  · exact n11322_0_0j5
  · exact n11322_0_0j6
  · exact n11322_0_0j7
  · exact n11322_0_0j8
  · exact n11322_0_0j9
  · exact n11322_0_0j10
private theorem n11323_0_0j0 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t0
private theorem n11323_0_0j1 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t1
private theorem n11323_0_0j2 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t2
private theorem n11323_0_0j3 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t3
private theorem n11323_0_0j5 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t5
private theorem n11323_0_0j6 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11323_0_0v (fun _ => activeSpan139) n11323_0_0t6
private theorem n11323_0_0j7 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t7
private theorem n11323_0_0j8 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t8
private theorem n11323_0_0j9 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11323_0_0v (by simp) n11323_0_0t9
private theorem n11323_0_0j4 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11323_valid endpointValue11324_valid endpointPass11323_4
private theorem n11323_0_0j10 : SpanFeatureComponent (atomOwner ⟨11323,by decide⟩) 139 (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) (⟨29201179,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11323_valid endpointValue11324_valid endpointPass11323_10
theorem atomReplay11323 : Numerics.SpanFeatureBounds (atomOwner ⟨11323,by decide⟩) (atomSpan ⟨11323,by decide⟩) (atomLeft ⟨11323,by decide⟩) (atomRight ⟨11323,by decide⟩) := by
  have hs : atomSpan ⟨11323,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11323,by decide⟩ = (⟨31536888499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11323,by decide⟩ = (⟨29201179,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11323_0_0j0
  · exact n11323_0_0j1
  · exact n11323_0_0j2
  · exact n11323_0_0j3
  · exact n11323_0_0j4
  · exact n11323_0_0j5
  · exact n11323_0_0j6
  · exact n11323_0_0j7
  · exact n11323_0_0j8
  · exact n11323_0_0j9
  · exact n11323_0_0j10
private theorem n11324_0_0j0 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t0
private theorem n11324_0_0j1 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t1
private theorem n11324_0_0j2 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t2
private theorem n11324_0_0j3 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t3
private theorem n11324_0_0j5 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t5
private theorem n11324_0_0j6 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11324_0_0v (fun _ => activeSpan139) n11324_0_0t6
private theorem n11324_0_0j7 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t7
private theorem n11324_0_0j8 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t8
private theorem n11324_0_0j9 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11324_0_0v (by simp) n11324_0_0t9
private theorem n11324_0_0j4 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11324_valid endpointValue11325_valid endpointPass11324_4
private theorem n11324_0_0j10 : SpanFeatureComponent (atomOwner ⟨11324,by decide⟩) 139 (⟨29201179,41943040,by decide,by decide⟩ : ℚ) (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11324_valid endpointValue11325_valid endpointPass11324_10
theorem atomReplay11324 : Numerics.SpanFeatureBounds (atomOwner ⟨11324,by decide⟩) (atomSpan ⟨11324,by decide⟩) (atomLeft ⟨11324,by decide⟩) (atomRight ⟨11324,by decide⟩) := by
  have hs : atomSpan ⟨11324,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11324,by decide⟩ = (⟨29201179,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11324,by decide⟩ = (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11324_0_0j0
  · exact n11324_0_0j1
  · exact n11324_0_0j2
  · exact n11324_0_0j3
  · exact n11324_0_0j4
  · exact n11324_0_0j5
  · exact n11324_0_0j6
  · exact n11324_0_0j7
  · exact n11324_0_0j8
  · exact n11324_0_0j9
  · exact n11324_0_0j10
private theorem n11325_0_0j0 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t0
private theorem n11325_0_0j1 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t1
private theorem n11325_0_0j2 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t2
private theorem n11325_0_0j3 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t3
private theorem n11325_0_0j5 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t5
private theorem n11325_0_0j6 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11325_0_0v (fun _ => activeSpan139) n11325_0_0t6
private theorem n11325_0_0j7 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t7
private theorem n11325_0_0j8 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t8
private theorem n11325_0_0j9 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11325_0_0v (by simp) n11325_0_0t9
private theorem n11325_0_0j4 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11325_valid endpointValue11326_valid endpointPass11325_4
private theorem n11325_0_0j10 : SpanFeatureComponent (atomOwner ⟨11325,by decide⟩) 139 (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) (⟨12319549,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11325_valid endpointValue11326_valid endpointPass11325_10
theorem atomReplay11325 : Numerics.SpanFeatureBounds (atomOwner ⟨11325,by decide⟩) (atomSpan ⟨11325,by decide⟩) (atomLeft ⟨11325,by decide⟩) (atomRight ⟨11325,by decide⟩) := by
  have hs : atomSpan ⟨11325,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11325,by decide⟩ = (⟨31537658969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11325,by decide⟩ = (⟨12319549,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11325_0_0j0
  · exact n11325_0_0j1
  · exact n11325_0_0j2
  · exact n11325_0_0j3
  · exact n11325_0_0j4
  · exact n11325_0_0j5
  · exact n11325_0_0j6
  · exact n11325_0_0j7
  · exact n11325_0_0j8
  · exact n11325_0_0j9
  · exact n11325_0_0j10
private theorem n11326_0_0j0 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t0
private theorem n11326_0_0j1 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t1
private theorem n11326_0_0j2 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t2
private theorem n11326_0_0j3 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t3
private theorem n11326_0_0j5 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t5
private theorem n11326_0_0j6 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11326_0_0v (fun _ => activeSpan139) n11326_0_0t6
private theorem n11326_0_0j7 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t7
private theorem n11326_0_0j8 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t8
private theorem n11326_0_0j9 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11326_0_0v (by simp) n11326_0_0t9
private theorem n11326_0_0j4 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11326_valid endpointValue11327_valid endpointPass11326_4
private theorem n11326_0_0j10 : SpanFeatureComponent (atomOwner ⟨11326,by decide⟩) 139 (⟨12319549,17694720,by decide,by decide⟩ : ℚ) (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11326_valid endpointValue11327_valid endpointPass11326_10
theorem atomReplay11326 : Numerics.SpanFeatureBounds (atomOwner ⟨11326,by decide⟩) (atomSpan ⟨11326,by decide⟩) (atomLeft ⟨11326,by decide⟩) (atomRight ⟨11326,by decide⟩) := by
  have hs : atomSpan ⟨11326,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11326,by decide⟩ = (⟨12319549,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11326,by decide⟩ = (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11326_0_0j0
  · exact n11326_0_0j1
  · exact n11326_0_0j2
  · exact n11326_0_0j3
  · exact n11326_0_0j4
  · exact n11326_0_0j5
  · exact n11326_0_0j6
  · exact n11326_0_0j7
  · exact n11326_0_0j8
  · exact n11326_0_0j9
  · exact n11326_0_0j10
private theorem n11327_0_0j0 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t0
private theorem n11327_0_0j1 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t1
private theorem n11327_0_0j2 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t2
private theorem n11327_0_0j3 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t3
private theorem n11327_0_0j5 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t5
private theorem n11327_0_0j6 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11327_0_0v (fun _ => activeSpan139) n11327_0_0t6
private theorem n11327_0_0j7 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t7
private theorem n11327_0_0j8 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t8
private theorem n11327_0_0j9 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11327_0_0v (by simp) n11327_0_0t9
private theorem n11327_0_0j4 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11327_valid endpointValue11328_valid endpointPass11327_4
private theorem n11327_0_0j10 : SpanFeatureComponent (atomOwner ⟨11327,by decide⟩) 139 (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11327_valid endpointValue11328_valid endpointPass11327_10
theorem atomReplay11327 : Numerics.SpanFeatureBounds (atomOwner ⟨11327,by decide⟩) (atomSpan ⟨11327,by decide⟩) (atomLeft ⟨11327,by decide⟩) (atomRight ⟨11327,by decide⟩) := by
  have hs : atomSpan ⟨11327,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11327,by decide⟩ = (⟨1168090101,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11327,by decide⟩ = (⟨3942352603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11327_0_0j0
  · exact n11327_0_0j1
  · exact n11327_0_0j2
  · exact n11327_0_0j3
  · exact n11327_0_0j4
  · exact n11327_0_0j5
  · exact n11327_0_0j6
  · exact n11327_0_0j7
  · exact n11327_0_0j8
  · exact n11327_0_0j9
  · exact n11327_0_0j10

theorem replayPart353 : CoversIndices AtomReplayed 11296 11328 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11296 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11296
  · intro h
    exact atomReplay11297
  · intro h
    exact atomReplay11298
  · intro h
    exact atomReplay11299
  · intro h
    exact atomReplay11300
  · intro h
    exact atomReplay11301
  · intro h
    exact atomReplay11302
  · intro h
    exact atomReplay11303
  · intro h
    exact atomReplay11304
  · intro h
    exact atomReplay11305
  · intro h
    exact atomReplay11306
  · intro h
    exact atomReplay11307
  · intro h
    exact atomReplay11308
  · intro h
    exact atomReplay11309
  · intro h
    exact atomReplay11310
  · intro h
    exact atomReplay11311
  · intro h
    exact atomReplay11312
  · intro h
    exact atomReplay11313
  · intro h
    exact atomReplay11314
  · intro h
    exact atomReplay11315
  · intro h
    exact atomReplay11316
  · intro h
    exact atomReplay11317
  · intro h
    exact atomReplay11318
  · intro h
    exact atomReplay11319
  · intro h
    exact atomReplay11320
  · intro h
    exact atomReplay11321
  · intro h
    exact atomReplay11322
  · intro h
    exact atomReplay11323
  · intro h
    exact atomReplay11324
  · intro h
    exact atomReplay11325
  · intro h
    exact atomReplay11326
  · intro h
    exact atomReplay11327
end Frankl.CertificateFeature
