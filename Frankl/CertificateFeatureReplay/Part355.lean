import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part355
import Frankl.CertificateFeatureReplay.Part353
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11360_0_0j0 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t0
private theorem n11360_0_0j1 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t1
private theorem n11360_0_0j2 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t2
private theorem n11360_0_0j3 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t3
private theorem n11360_0_0j5 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t5
private theorem n11360_0_0j6 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11360_0_0v (fun _ => activeSpan139) n11360_0_0t6
private theorem n11360_0_0j7 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t7
private theorem n11360_0_0j8 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t8
private theorem n11360_0_0j9 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11360_0_0v (by simp) n11360_0_0t9
private theorem n11360_0_0j4 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11360_valid endpointValue11361_valid endpointPass11360_4
private theorem n11360_0_0j10 : SpanFeatureComponent (atomOwner ⟨11360,by decide⟩) 139 (⟨146072369,209715200,by decide,by decide⟩ : ℚ) (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11360_valid endpointValue11361_valid endpointPass11360_10
theorem atomReplay11360 : Numerics.SpanFeatureBounds (atomOwner ⟨11360,by decide⟩) (atomSpan ⟨11360,by decide⟩) (atomLeft ⟨11360,by decide⟩) (atomRight ⟨11360,by decide⟩) := by
  have hs : atomSpan ⟨11360,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11360,by decide⟩ = (⟨146072369,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11360,by decide⟩ = (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11360_0_0j0
  · exact n11360_0_0j1
  · exact n11360_0_0j2
  · exact n11360_0_0j3
  · exact n11360_0_0j4
  · exact n11360_0_0j5
  · exact n11360_0_0j6
  · exact n11360_0_0j7
  · exact n11360_0_0j8
  · exact n11360_0_0j9
  · exact n11360_0_0j10
private theorem n11361_0_0j0 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t0
private theorem n11361_0_0j1 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t1
private theorem n11361_0_0j2 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t2
private theorem n11361_0_0j3 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t3
private theorem n11361_0_0j5 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t5
private theorem n11361_0_0j6 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11361_0_0v (fun _ => activeSpan139) n11361_0_0t6
private theorem n11361_0_0j7 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t7
private theorem n11361_0_0j8 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t8
private theorem n11361_0_0j9 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11361_0_0v (by simp) n11361_0_0t9
private theorem n11361_0_0j4 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11361_valid endpointValue11362_valid endpointPass11361_4
private theorem n11361_0_0j10 : SpanFeatureComponent (atomOwner ⟨11361,by decide⟩) 139 (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) (⟨493007113,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11361_valid endpointValue11362_valid endpointPass11361_10
theorem atomReplay11361 : Numerics.SpanFeatureBounds (atomOwner ⟨11361,by decide⟩) (atomSpan ⟨11361,by decide⟩) (atomLeft ⟨11361,by decide⟩) (atomRight ⟨11361,by decide⟩) := by
  have hs : atomSpan ⟨11361,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11361,by decide⟩ = (⟨6310408633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11361,by decide⟩ = (⟨493007113,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11361_0_0j0
  · exact n11361_0_0j1
  · exact n11361_0_0j2
  · exact n11361_0_0j3
  · exact n11361_0_0j4
  · exact n11361_0_0j5
  · exact n11361_0_0j6
  · exact n11361_0_0j7
  · exact n11361_0_0j8
  · exact n11361_0_0j9
  · exact n11361_0_0j10
private theorem n11362_0_0j0 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t0
private theorem n11362_0_0j1 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t1
private theorem n11362_0_0j2 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t2
private theorem n11362_0_0j3 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t3
private theorem n11362_0_0j5 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t5
private theorem n11362_0_0j6 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11362_0_0v (fun _ => activeSpan139) n11362_0_0t6
private theorem n11362_0_0j7 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t7
private theorem n11362_0_0j8 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t8
private theorem n11362_0_0j9 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11362_0_0v (by simp) n11362_0_0t9
private theorem n11362_0_0j4 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11362_valid endpointValue11363_valid endpointPass11362_4
private theorem n11362_0_0j10 : SpanFeatureComponent (atomOwner ⟨11362,by decide⟩) 139 (⟨493007113,707788800,by decide,by decide⟩ : ℚ) (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11362_valid endpointValue11363_valid endpointPass11362_10
theorem atomReplay11362 : Numerics.SpanFeatureBounds (atomOwner ⟨11362,by decide⟩) (atomSpan ⟨11362,by decide⟩) (atomLeft ⟨11362,by decide⟩) (atomRight ⟨11362,by decide⟩) := by
  have hs : atomSpan ⟨11362,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11362,by decide⟩ = (⟨493007113,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11362,by decide⟩ = (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11362_0_0j0
  · exact n11362_0_0j1
  · exact n11362_0_0j2
  · exact n11362_0_0j3
  · exact n11362_0_0j4
  · exact n11362_0_0j5
  · exact n11362_0_0j6
  · exact n11362_0_0j7
  · exact n11362_0_0j8
  · exact n11362_0_0j9
  · exact n11362_0_0j10
private theorem n11363_0_0j0 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t0
private theorem n11363_0_0j1 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t1
private theorem n11363_0_0j2 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t2
private theorem n11363_0_0j3 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t3
private theorem n11363_0_0j5 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t5
private theorem n11363_0_0j6 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11363_0_0v (fun _ => activeSpan139) n11363_0_0t6
private theorem n11363_0_0j7 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t7
private theorem n11363_0_0j8 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t8
private theorem n11363_0_0j9 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11363_0_0v (by simp) n11363_0_0t9
private theorem n11363_0_0j4 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11363_valid endpointValue11364_valid endpointPass11363_4
private theorem n11363_0_0j10 : SpanFeatureComponent (atomOwner ⟨11363,by decide⟩) 139 (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11363_valid endpointValue11364_valid endpointPass11363_10
theorem atomReplay11363 : Numerics.SpanFeatureBounds (atomOwner ⟨11363,by decide⟩) (atomSpan ⟨11363,by decide⟩) (atomLeft ⟨11363,by decide⟩) (atomRight ⟨11363,by decide⟩) := by
  have hs : atomSpan ⟨11363,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11363,by decide⟩ = (⟨1168624737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11363,by decide⟩ = (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11363_0_0j0
  · exact n11363_0_0j1
  · exact n11363_0_0j2
  · exact n11363_0_0j3
  · exact n11363_0_0j4
  · exact n11363_0_0j5
  · exact n11363_0_0j6
  · exact n11363_0_0j7
  · exact n11363_0_0j8
  · exact n11363_0_0j9
  · exact n11363_0_0j10
private theorem n11364_0_0j0 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t0
private theorem n11364_0_0j1 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t1
private theorem n11364_0_0j2 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t2
private theorem n11364_0_0j3 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t3
private theorem n11364_0_0j5 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t5
private theorem n11364_0_0j6 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11364_0_0v (fun _ => activeSpan139) n11364_0_0t6
private theorem n11364_0_0j7 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t7
private theorem n11364_0_0j8 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t8
private theorem n11364_0_0j9 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11364_0_0v (by simp) n11364_0_0t9
private theorem n11364_0_0j4 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11364_valid endpointValue11365_valid endpointPass11364_4
private theorem n11364_0_0j10 : SpanFeatureComponent (atomOwner ⟨11364,by decide⟩) 139 (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11364_valid endpointValue11365_valid endpointPass11364_10
theorem atomReplay11364 : Numerics.SpanFeatureBounds (atomOwner ⟨11364,by decide⟩) (atomSpan ⟨11364,by decide⟩) (atomLeft ⟨11364,by decide⟩) (atomRight ⟨11364,by decide⟩) := by
  have hs : atomSpan ⟨11364,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11364,by decide⟩ = (⟨788832029,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11364,by decide⟩ = (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11364_0_0j0
  · exact n11364_0_0j1
  · exact n11364_0_0j2
  · exact n11364_0_0j3
  · exact n11364_0_0j4
  · exact n11364_0_0j5
  · exact n11364_0_0j6
  · exact n11364_0_0j7
  · exact n11364_0_0j8
  · exact n11364_0_0j9
  · exact n11364_0_0j10
private theorem n11365_0_0j0 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t0
private theorem n11365_0_0j1 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t1
private theorem n11365_0_0j2 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t2
private theorem n11365_0_0j3 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t3
private theorem n11365_0_0j5 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t5
private theorem n11365_0_0j6 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11365_0_0v (fun _ => activeSpan139) n11365_0_0t6
private theorem n11365_0_0j7 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t7
private theorem n11365_0_0j8 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t8
private theorem n11365_0_0j9 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11365_0_0v (by simp) n11365_0_0t9
private theorem n11365_0_0j4 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11365_valid endpointValue11366_valid endpointPass11365_4
private theorem n11365_0_0j10 : SpanFeatureComponent (atomOwner ⟨11365,by decide⟩) 139 (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) (⟨7133,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11365_valid endpointValue11366_valid endpointPass11365_10
theorem atomReplay11365 : Numerics.SpanFeatureBounds (atomOwner ⟨11365,by decide⟩) (atomSpan ⟨11365,by decide⟩) (atomLeft ⟨11365,by decide⟩) (atomRight ⟨11365,by decide⟩) := by
  have hs : atomSpan ⟨11365,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11365,by decide⟩ = (⟨31553695009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11365,by decide⟩ = (⟨7133,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11365_0_0j0
  · exact n11365_0_0j1
  · exact n11365_0_0j2
  · exact n11365_0_0j3
  · exact n11365_0_0j4
  · exact n11365_0_0j5
  · exact n11365_0_0j6
  · exact n11365_0_0j7
  · exact n11365_0_0j8
  · exact n11365_0_0j9
  · exact n11365_0_0j10
private theorem n11366_0_0j0 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t0
private theorem n11366_0_0j1 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t1
private theorem n11366_0_0j2 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t2
private theorem n11366_0_0j3 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t3
private theorem n11366_0_0j5 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t5
private theorem n11366_0_0j6 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11366_0_0v (fun _ => activeSpan139) n11366_0_0t6
private theorem n11366_0_0j7 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t7
private theorem n11366_0_0j8 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t8
private theorem n11366_0_0j9 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11366_0_0v (by simp) n11366_0_0t9
private theorem n11366_0_0j4 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11366_valid endpointValue11367_valid endpointPass11366_4
private theorem n11366_0_0j10 : SpanFeatureComponent (atomOwner ⟨11366,by decide⟩) 139 (⟨7133,10240,by decide,by decide⟩ : ℚ) (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11366_valid endpointValue11367_valid endpointPass11366_10
theorem atomReplay11366 : Numerics.SpanFeatureBounds (atomOwner ⟨11366,by decide⟩) (atomSpan ⟨11366,by decide⟩) (atomLeft ⟨11366,by decide⟩) (atomRight ⟨11366,by decide⟩) := by
  have hs : atomSpan ⟨11366,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11366,by decide⟩ = (⟨7133,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11366,by decide⟩ = (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11366_0_0j0
  · exact n11366_0_0j1
  · exact n11366_0_0j2
  · exact n11366_0_0j3
  · exact n11366_0_0j4
  · exact n11366_0_0j5
  · exact n11366_0_0j6
  · exact n11366_0_0j7
  · exact n11366_0_0j8
  · exact n11366_0_0j9
  · exact n11366_0_0j10
private theorem n11367_0_0j0 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t0
private theorem n11367_0_0j1 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t1
private theorem n11367_0_0j2 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t2
private theorem n11367_0_0j3 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t3
private theorem n11367_0_0j5 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t5
private theorem n11367_0_0j6 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11367_0_0v (fun _ => activeSpan139) n11367_0_0t6
private theorem n11367_0_0j7 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t7
private theorem n11367_0_0j8 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t8
private theorem n11367_0_0j9 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11367_0_0v (by simp) n11367_0_0t9
private theorem n11367_0_0j4 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11367_valid endpointValue11368_valid endpointPass11367_4
private theorem n11367_0_0j10 : SpanFeatureComponent (atomOwner ⟨11367,by decide⟩) 139 (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11367_valid endpointValue11368_valid endpointPass11367_10
theorem atomReplay11367 : Numerics.SpanFeatureBounds (atomOwner ⟨11367,by decide⟩) (atomSpan ⟨11367,by decide⟩) (atomLeft ⟨11367,by decide⟩) (atomRight ⟨11367,by decide⟩) := by
  have hs : atomSpan ⟨11367,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11367,by decide⟩ = (⟨31554524447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11367,by decide⟩ = (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11367_0_0j0
  · exact n11367_0_0j1
  · exact n11367_0_0j2
  · exact n11367_0_0j3
  · exact n11367_0_0j4
  · exact n11367_0_0j5
  · exact n11367_0_0j6
  · exact n11367_0_0j7
  · exact n11367_0_0j8
  · exact n11367_0_0j9
  · exact n11367_0_0j10
private theorem n11368_0_0j0 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t0
private theorem n11368_0_0j1 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t1
private theorem n11368_0_0j2 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t2
private theorem n11368_0_0j3 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t3
private theorem n11368_0_0j5 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t5
private theorem n11368_0_0j6 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11368_0_0v (fun _ => activeSpan139) n11368_0_0t6
private theorem n11368_0_0j7 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t7
private theorem n11368_0_0j8 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t8
private theorem n11368_0_0j9 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11368_0_0v (by simp) n11368_0_0t9
private theorem n11368_0_0j4 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11368_valid endpointValue11369_valid endpointPass11368_4
private theorem n11368_0_0j10 : SpanFeatureComponent (atomOwner ⟨11368,by decide⟩) 139 (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) (⟨233743379,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11368_valid endpointValue11369_valid endpointPass11368_10
theorem atomReplay11368 : Numerics.SpanFeatureBounds (atomOwner ⟨11368,by decide⟩) (atomSpan ⟨11368,by decide⟩) (atomLeft ⟨11368,by decide⟩) (atomRight ⟨11368,by decide⟩) := by
  have hs : atomSpan ⟨11368,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11368,by decide⟩ = (⟨3944367503,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11368,by decide⟩ = (⟨233743379,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11368_0_0j0
  · exact n11368_0_0j1
  · exact n11368_0_0j2
  · exact n11368_0_0j3
  · exact n11368_0_0j4
  · exact n11368_0_0j5
  · exact n11368_0_0j6
  · exact n11368_0_0j7
  · exact n11368_0_0j8
  · exact n11368_0_0j9
  · exact n11368_0_0j10
private theorem n11369_0_0j0 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t0
private theorem n11369_0_0j1 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t1
private theorem n11369_0_0j2 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t2
private theorem n11369_0_0j3 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t3
private theorem n11369_0_0j5 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t5
private theorem n11369_0_0j6 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11369_0_0v (fun _ => activeSpan139) n11369_0_0t6
private theorem n11369_0_0j7 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t7
private theorem n11369_0_0j8 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t8
private theorem n11369_0_0j9 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11369_0_0v (by simp) n11369_0_0t9
private theorem n11369_0_0j4 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11369_valid endpointValue11370_valid endpointPass11369_4
private theorem n11369_0_0j10 : SpanFeatureComponent (atomOwner ⟨11369,by decide⟩) 139 (⟨233743379,335544320,by decide,by decide⟩ : ℚ) (⟨493058951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11369_valid endpointValue11370_valid endpointPass11369_10
theorem atomReplay11369 : Numerics.SpanFeatureBounds (atomOwner ⟨11369,by decide⟩) (atomSpan ⟨11369,by decide⟩) (atomLeft ⟨11369,by decide⟩) (atomRight ⟨11369,by decide⟩) := by
  have hs : atomSpan ⟨11369,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11369,by decide⟩ = (⟨233743379,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11369,by decide⟩ = (⟨493058951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11369_0_0j0
  · exact n11369_0_0j1
  · exact n11369_0_0j2
  · exact n11369_0_0j3
  · exact n11369_0_0j4
  · exact n11369_0_0j5
  · exact n11369_0_0j6
  · exact n11369_0_0j7
  · exact n11369_0_0j8
  · exact n11369_0_0j9
  · exact n11369_0_0j10
private theorem n11370_0_0j0 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t0
private theorem n11370_0_0j1 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t1
private theorem n11370_0_0j2 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t2
private theorem n11370_0_0j3 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t3
private theorem n11370_0_0j5 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t5
private theorem n11370_0_0j6 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11370_0_0v (fun _ => activeSpan139) n11370_0_0t6
private theorem n11370_0_0j7 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t7
private theorem n11370_0_0j8 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t8
private theorem n11370_0_0j9 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11370_0_0v (by simp) n11370_0_0t9
private theorem n11370_0_0j4 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11370_valid endpointValue11371_valid endpointPass11370_4
private theorem n11370_0_0j10 : SpanFeatureComponent (atomOwner ⟨11370,by decide⟩) 139 (⟨493058951,707788800,by decide,by decide⟩ : ℚ) (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11370_valid endpointValue11371_valid endpointPass11370_10
theorem atomReplay11370 : Numerics.SpanFeatureBounds (atomOwner ⟨11370,by decide⟩) (atomSpan ⟨11370,by decide⟩) (atomLeft ⟨11370,by decide⟩) (atomRight ⟨11370,by decide⟩) := by
  have hs : atomSpan ⟨11370,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11370,by decide⟩ = (⟨493058951,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11370,by decide⟩ = (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11370_0_0j0
  · exact n11370_0_0j1
  · exact n11370_0_0j2
  · exact n11370_0_0j3
  · exact n11370_0_0j4
  · exact n11370_0_0j5
  · exact n11370_0_0j6
  · exact n11370_0_0j7
  · exact n11370_0_0j8
  · exact n11370_0_0j9
  · exact n11370_0_0j10
private theorem n11371_0_0j0 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t0
private theorem n11371_0_0j1 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t1
private theorem n11371_0_0j2 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t2
private theorem n11371_0_0j3 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t3
private theorem n11371_0_0j5 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t5
private theorem n11371_0_0j6 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11371_0_0v (fun _ => activeSpan139) n11371_0_0t6
private theorem n11371_0_0j7 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t7
private theorem n11371_0_0j8 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t8
private theorem n11371_0_0j9 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11371_0_0v (by simp) n11371_0_0t9
private theorem n11371_0_0j4 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11371_valid endpointValue11372_valid endpointPass11371_4
private theorem n11371_0_0j10 : SpanFeatureComponent (atomOwner ⟨11371,by decide⟩) 139 (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) (⟨146095407,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11371_valid endpointValue11372_valid endpointPass11371_10
theorem atomReplay11371 : Numerics.SpanFeatureBounds (atomOwner ⟨11371,by decide⟩) (atomSpan ⟨11371,by decide⟩) (atomLeft ⟨11371,by decide⟩) (atomRight ⟨11371,by decide⟩) := by
  have hs : atomSpan ⟨11371,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11371,by decide⟩ = (⟨6311238023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11371,by decide⟩ = (⟨146095407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11371_0_0j0
  · exact n11371_0_0j1
  · exact n11371_0_0j2
  · exact n11371_0_0j3
  · exact n11371_0_0j4
  · exact n11371_0_0j5
  · exact n11371_0_0j6
  · exact n11371_0_0j7
  · exact n11371_0_0j8
  · exact n11371_0_0j9
  · exact n11371_0_0j10
private theorem n11372_0_0j0 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t0
private theorem n11372_0_0j1 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t1
private theorem n11372_0_0j2 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t2
private theorem n11372_0_0j3 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t3
private theorem n11372_0_0j5 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t5
private theorem n11372_0_0j6 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11372_0_0v (fun _ => activeSpan139) n11372_0_0t6
private theorem n11372_0_0j7 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t7
private theorem n11372_0_0j8 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t8
private theorem n11372_0_0j9 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11372_0_0v (by simp) n11372_0_0t9
private theorem n11372_0_0j4 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11372_valid endpointValue11373_valid endpointPass11372_4
private theorem n11372_0_0j10 : SpanFeatureComponent (atomOwner ⟨11372,by decide⟩) 139 (⟨146095407,209715200,by decide,by decide⟩ : ℚ) (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11372_valid endpointValue11373_valid endpointPass11372_10
theorem atomReplay11372 : Numerics.SpanFeatureBounds (atomOwner ⟨11372,by decide⟩) (atomSpan ⟨11372,by decide⟩) (atomLeft ⟨11372,by decide⟩) (atomRight ⟨11372,by decide⟩) := by
  have hs : atomSpan ⟨11372,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11372,by decide⟩ = (⟨146095407,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11372,by decide⟩ = (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11372_0_0j0
  · exact n11372_0_0j1
  · exact n11372_0_0j2
  · exact n11372_0_0j3
  · exact n11372_0_0j4
  · exact n11372_0_0j5
  · exact n11372_0_0j6
  · exact n11372_0_0j7
  · exact n11372_0_0j8
  · exact n11372_0_0j9
  · exact n11372_0_0j10
private theorem n11373_0_0j0 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t0
private theorem n11373_0_0j1 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t1
private theorem n11373_0_0j2 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t2
private theorem n11373_0_0j3 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t3
private theorem n11373_0_0j5 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t5
private theorem n11373_0_0j6 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11373_0_0v (fun _ => activeSpan139) n11373_0_0t6
private theorem n11373_0_0j7 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t7
private theorem n11373_0_0j8 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t8
private theorem n11373_0_0j9 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11373_0_0v (by simp) n11373_0_0t9
private theorem n11373_0_0j4 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11373_valid endpointValue11374_valid endpointPass11373_4
private theorem n11373_0_0j10 : SpanFeatureComponent (atomOwner ⟨11373,by decide⟩) 139 (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) (⟨12327127,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11373_valid endpointValue11374_valid endpointPass11373_10
theorem atomReplay11373 : Numerics.SpanFeatureBounds (atomOwner ⟨11373,by decide⟩) (atomSpan ⟨11373,by decide⟩) (atomLeft ⟨11373,by decide⟩) (atomRight ⟨11373,by decide⟩) := by
  have hs : atomSpan ⟨11373,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11373,by decide⟩ = (⟨31557026249,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11373,by decide⟩ = (⟨12327127,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11373_0_0j0
  · exact n11373_0_0j1
  · exact n11373_0_0j2
  · exact n11373_0_0j3
  · exact n11373_0_0j4
  · exact n11373_0_0j5
  · exact n11373_0_0j6
  · exact n11373_0_0j7
  · exact n11373_0_0j8
  · exact n11373_0_0j9
  · exact n11373_0_0j10
private theorem n11374_0_0j0 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t0
private theorem n11374_0_0j1 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t1
private theorem n11374_0_0j2 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t2
private theorem n11374_0_0j3 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t3
private theorem n11374_0_0j5 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t5
private theorem n11374_0_0j6 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11374_0_0v (fun _ => activeSpan139) n11374_0_0t6
private theorem n11374_0_0j7 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t7
private theorem n11374_0_0j8 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t8
private theorem n11374_0_0j9 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11374_0_0v (by simp) n11374_0_0t9
private theorem n11374_0_0j4 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11374_valid endpointValue11375_valid endpointPass11374_4
private theorem n11374_0_0j10 : SpanFeatureComponent (atomOwner ⟨11374,by decide⟩) 139 (⟨12327127,17694720,by decide,by decide⟩ : ℚ) (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11374_valid endpointValue11375_valid endpointPass11374_10
theorem atomReplay11374 : Numerics.SpanFeatureBounds (atomOwner ⟨11374,by decide⟩) (atomSpan ⟨11374,by decide⟩) (atomLeft ⟨11374,by decide⟩) (atomRight ⟨11374,by decide⟩) := by
  have hs : atomSpan ⟨11374,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11374,by decide⟩ = (⟨12327127,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11374,by decide⟩ = (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11374_0_0j0
  · exact n11374_0_0j1
  · exact n11374_0_0j2
  · exact n11374_0_0j3
  · exact n11374_0_0j4
  · exact n11374_0_0j5
  · exact n11374_0_0j6
  · exact n11374_0_0j7
  · exact n11374_0_0j8
  · exact n11374_0_0j9
  · exact n11374_0_0j10
private theorem n11375_0_0j0 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t0
private theorem n11375_0_0j1 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t1
private theorem n11375_0_0j2 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t2
private theorem n11375_0_0j3 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t3
private theorem n11375_0_0j5 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t5
private theorem n11375_0_0j6 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11375_0_0v (fun _ => activeSpan139) n11375_0_0t6
private theorem n11375_0_0j7 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t7
private theorem n11375_0_0j8 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t8
private theorem n11375_0_0j9 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11375_0_0v (by simp) n11375_0_0t9
private theorem n11375_0_0j4 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11375_valid endpointValue11376_valid endpointPass11375_4
private theorem n11375_0_0j10 : SpanFeatureComponent (atomOwner ⟨11375,by decide⟩) 139 (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11375_valid endpointValue11376_valid endpointPass11375_10
theorem atomReplay11375 : Numerics.SpanFeatureBounds (atomOwner ⟨11375,by decide⟩) (atomSpan ⟨11375,by decide⟩) (atomLeft ⟨11375,by decide⟩) (atomRight ⟨11375,by decide⟩) := by
  have hs : atomSpan ⟨11375,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11375,by decide⟩ = (⟨1168809797,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11375,by decide⟩ = (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11375_0_0j0
  · exact n11375_0_0j1
  · exact n11375_0_0j2
  · exact n11375_0_0j3
  · exact n11375_0_0j4
  · exact n11375_0_0j5
  · exact n11375_0_0j6
  · exact n11375_0_0j7
  · exact n11375_0_0j8
  · exact n11375_0_0j9
  · exact n11375_0_0j10
private theorem n11376_0_0j0 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t0
private theorem n11376_0_0j1 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t1
private theorem n11376_0_0j2 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t2
private theorem n11376_0_0j3 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t3
private theorem n11376_0_0j5 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t5
private theorem n11376_0_0j6 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11376_0_0v (fun _ => activeSpan139) n11376_0_0t6
private theorem n11376_0_0j7 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t7
private theorem n11376_0_0j8 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t8
private theorem n11376_0_0j9 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11376_0_0v (by simp) n11376_0_0t9
private theorem n11376_0_0j4 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11376_valid endpointValue11377_valid endpointPass11376_4
private theorem n11376_0_0j10 : SpanFeatureComponent (atomOwner ⟨11376,by decide⟩) 139 (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11376_valid endpointValue11377_valid endpointPass11376_10
theorem atomReplay11376 : Numerics.SpanFeatureBounds (atomOwner ⟨11376,by decide⟩) (atomSpan ⟨11376,by decide⟩) (atomLeft ⟨11376,by decide⟩) (atomRight ⟨11376,by decide⟩) := by
  have hs : atomSpan ⟨11376,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11376,by decide⟩ = (⟨788957111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11376,by decide⟩ = (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11376_0_0j0
  · exact n11376_0_0j1
  · exact n11376_0_0j2
  · exact n11376_0_0j3
  · exact n11376_0_0j4
  · exact n11376_0_0j5
  · exact n11376_0_0j6
  · exact n11376_0_0j7
  · exact n11376_0_0j8
  · exact n11376_0_0j9
  · exact n11376_0_0j10
private theorem n11377_0_0j0 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t0
private theorem n11377_0_0j1 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t1
private theorem n11377_0_0j2 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t2
private theorem n11377_0_0j3 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t3
private theorem n11377_0_0j5 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t5
private theorem n11377_0_0j6 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11377_0_0v (fun _ => activeSpan139) n11377_0_0t6
private theorem n11377_0_0j7 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t7
private theorem n11377_0_0j8 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t8
private theorem n11377_0_0j9 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11377_0_0v (by simp) n11377_0_0t9
private theorem n11377_0_0j4 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11377_valid endpointValue11378_valid endpointPass11377_4
private theorem n11377_0_0j10 : SpanFeatureComponent (atomOwner ⟨11377,by decide⟩) 139 (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) (⟨18263383,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11377_valid endpointValue11378_valid endpointPass11377_10
theorem atomReplay11377 : Numerics.SpanFeatureBounds (atomOwner ⟨11377,by decide⟩) (atomSpan ⟨11377,by decide⟩) (atomLeft ⟨11377,by decide⟩) (atomRight ⟨11377,by decide⟩) := by
  have hs : atomSpan ⟨11377,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11377,by decide⟩ = (⟨31558704877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11377,by decide⟩ = (⟨18263383,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11377_0_0j0
  · exact n11377_0_0j1
  · exact n11377_0_0j2
  · exact n11377_0_0j3
  · exact n11377_0_0j4
  · exact n11377_0_0j5
  · exact n11377_0_0j6
  · exact n11377_0_0j7
  · exact n11377_0_0j8
  · exact n11377_0_0j9
  · exact n11377_0_0j10
private theorem n11378_0_0j0 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t0
private theorem n11378_0_0j1 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t1
private theorem n11378_0_0j2 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t2
private theorem n11378_0_0j3 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t3
private theorem n11378_0_0j5 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t5
private theorem n11378_0_0j6 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11378_0_0v (fun _ => activeSpan139) n11378_0_0t6
private theorem n11378_0_0j7 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t7
private theorem n11378_0_0j8 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t8
private theorem n11378_0_0j9 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11378_0_0v (by simp) n11378_0_0t9
private theorem n11378_0_0j4 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11378_valid endpointValue11379_valid endpointPass11378_4
private theorem n11378_0_0j10 : SpanFeatureComponent (atomOwner ⟨11378,by decide⟩) 139 (⟨18263383,26214400,by decide,by decide⟩ : ℚ) (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11378_valid endpointValue11379_valid endpointPass11378_10
theorem atomReplay11378 : Numerics.SpanFeatureBounds (atomOwner ⟨11378,by decide⟩) (atomSpan ⟨11378,by decide⟩) (atomLeft ⟨11378,by decide⟩) (atomRight ⟨11378,by decide⟩) := by
  have hs : atomSpan ⟨11378,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11378,by decide⟩ = (⟨18263383,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11378,by decide⟩ = (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11378_0_0j0
  · exact n11378_0_0j1
  · exact n11378_0_0j2
  · exact n11378_0_0j3
  · exact n11378_0_0j4
  · exact n11378_0_0j5
  · exact n11378_0_0j6
  · exact n11378_0_0j7
  · exact n11378_0_0j8
  · exact n11378_0_0j9
  · exact n11378_0_0j10
private theorem n11379_0_0j0 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t0
private theorem n11379_0_0j1 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t1
private theorem n11379_0_0j2 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t2
private theorem n11379_0_0j3 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t3
private theorem n11379_0_0j5 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t5
private theorem n11379_0_0j6 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11379_0_0v (fun _ => activeSpan139) n11379_0_0t6
private theorem n11379_0_0j7 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t7
private theorem n11379_0_0j8 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t8
private theorem n11379_0_0j9 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11379_0_0v (by simp) n11379_0_0t9
private theorem n11379_0_0j4 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11379_valid endpointValue11380_valid endpointPass11379_4
private theorem n11379_0_0j10 : SpanFeatureComponent (atomOwner ⟨11379,by decide⟩) 139 (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11379_valid endpointValue11380_valid endpointPass11379_10
theorem atomReplay11379 : Numerics.SpanFeatureBounds (atomOwner ⟨11379,by decide⟩) (atomSpan ⟨11379,by decide⟩) (atomLeft ⟨11379,by decide⟩) (atomRight ⟨11379,by decide⟩) := by
  have hs : atomSpan ⟨11379,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11379,by decide⟩ = (⟨1262381891,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11379,by decide⟩ = (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11379_0_0j0
  · exact n11379_0_0j1
  · exact n11379_0_0j2
  · exact n11379_0_0j3
  · exact n11379_0_0j4
  · exact n11379_0_0j5
  · exact n11379_0_0j6
  · exact n11379_0_0j7
  · exact n11379_0_0j8
  · exact n11379_0_0j9
  · exact n11379_0_0j10
private theorem n11380_0_0j0 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t0
private theorem n11380_0_0j1 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t1
private theorem n11380_0_0j2 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t2
private theorem n11380_0_0j3 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t3
private theorem n11380_0_0j5 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t5
private theorem n11380_0_0j6 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11380_0_0v (fun _ => activeSpan139) n11380_0_0t6
private theorem n11380_0_0j7 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t7
private theorem n11380_0_0j8 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t8
private theorem n11380_0_0j9 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11380_0_0v (by simp) n11380_0_0t9
private theorem n11380_0_0j4 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11380_valid endpointValue11381_valid endpointPass11380_4
private theorem n11380_0_0j10 : SpanFeatureComponent (atomOwner ⟨11380,by decide⟩) 139 (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) (⟨233780679,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11380_valid endpointValue11381_valid endpointPass11380_10
theorem atomReplay11380 : Numerics.SpanFeatureBounds (atomOwner ⟨11380,by decide⟩) (atomSpan ⟨11380,by decide⟩) (atomLeft ⟨11380,by decide⟩) (atomRight ⟨11380,by decide⟩) := by
  have hs : atomSpan ⟨11380,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11380,by decide⟩ = (⟨3944996153,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11380,by decide⟩ = (⟨233780679,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11380_0_0j0
  · exact n11380_0_0j1
  · exact n11380_0_0j2
  · exact n11380_0_0j3
  · exact n11380_0_0j4
  · exact n11380_0_0j5
  · exact n11380_0_0j6
  · exact n11380_0_0j7
  · exact n11380_0_0j8
  · exact n11380_0_0j9
  · exact n11380_0_0j10
private theorem n11381_0_0j0 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t0
private theorem n11381_0_0j1 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t1
private theorem n11381_0_0j2 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t2
private theorem n11381_0_0j3 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t3
private theorem n11381_0_0j5 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t5
private theorem n11381_0_0j6 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11381_0_0v (fun _ => activeSpan139) n11381_0_0t6
private theorem n11381_0_0j7 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t7
private theorem n11381_0_0j8 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t8
private theorem n11381_0_0j9 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11381_0_0v (by simp) n11381_0_0t9
private theorem n11381_0_0j4 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11381_valid endpointValue11382_valid endpointPass11381_4
private theorem n11381_0_0j10 : SpanFeatureComponent (atomOwner ⟨11381,by decide⟩) 139 (⟨233780679,335544320,by decide,by decide⟩ : ℚ) (⟨7705277,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11381_valid endpointValue11382_valid endpointPass11381_10
theorem atomReplay11381 : Numerics.SpanFeatureBounds (atomOwner ⟨11381,by decide⟩) (atomSpan ⟨11381,by decide⟩) (atomLeft ⟨11381,by decide⟩) (atomRight ⟨11381,by decide⟩) := by
  have hs : atomSpan ⟨11381,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11381,by decide⟩ = (⟨233780679,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11381,by decide⟩ = (⟨7705277,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11381_0_0j0
  · exact n11381_0_0j1
  · exact n11381_0_0j2
  · exact n11381_0_0j3
  · exact n11381_0_0j4
  · exact n11381_0_0j5
  · exact n11381_0_0j6
  · exact n11381_0_0j7
  · exact n11381_0_0j8
  · exact n11381_0_0j9
  · exact n11381_0_0j10
private theorem n11382_0_0j0 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t0
private theorem n11382_0_0j1 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t1
private theorem n11382_0_0j2 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t2
private theorem n11382_0_0j3 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t3
private theorem n11382_0_0j5 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t5
private theorem n11382_0_0j6 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11382_0_0v (fun _ => activeSpan139) n11382_0_0t6
private theorem n11382_0_0j7 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t7
private theorem n11382_0_0j8 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t8
private theorem n11382_0_0j9 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11382_0_0v (by simp) n11382_0_0t9
private theorem n11382_0_0j4 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11382_valid endpointValue11383_valid endpointPass11382_4
private theorem n11382_0_0j10 : SpanFeatureComponent (atomOwner ⟨11382,by decide⟩) 139 (⟨7705277,11059200,by decide,by decide⟩ : ℚ) (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11382_valid endpointValue11383_valid endpointPass11382_10
theorem atomReplay11382 : Numerics.SpanFeatureBounds (atomOwner ⟨11382,by decide⟩) (atomSpan ⟨11382,by decide⟩) (atomLeft ⟨11382,by decide⟩) (atomRight ⟨11382,by decide⟩) := by
  have hs : atomSpan ⟨11382,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11382,by decide⟩ = (⟨7705277,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11382,by decide⟩ = (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11382_0_0j0
  · exact n11382_0_0j1
  · exact n11382_0_0j2
  · exact n11382_0_0j3
  · exact n11382_0_0j4
  · exact n11382_0_0j5
  · exact n11382_0_0j6
  · exact n11382_0_0j7
  · exact n11382_0_0j8
  · exact n11382_0_0j9
  · exact n11382_0_0j10
private theorem n11383_0_0j0 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t0
private theorem n11383_0_0j1 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t1
private theorem n11383_0_0j2 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t2
private theorem n11383_0_0j3 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t3
private theorem n11383_0_0j5 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t5
private theorem n11383_0_0j6 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11383_0_0v (fun _ => activeSpan139) n11383_0_0t6
private theorem n11383_0_0j7 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t7
private theorem n11383_0_0j8 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t8
private theorem n11383_0_0j9 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11383_0_0v (by simp) n11383_0_0t9
private theorem n11383_0_0j4 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11383_valid endpointValue11384_valid endpointPass11383_4
private theorem n11383_0_0j10 : SpanFeatureComponent (atomOwner ⟨11383,by decide⟩) 139 (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) (⟨29223761,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11383_valid endpointValue11384_valid endpointPass11383_10
theorem atomReplay11383 : Numerics.SpanFeatureBounds (atomOwner ⟨11383,by decide⟩) (atomSpan ⟨11383,by decide⟩) (atomLeft ⟨11383,by decide⟩) (atomRight ⟨11383,by decide⟩) := by
  have hs : atomSpan ⟨11383,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11383,by decide⟩ = (⟨31561237999,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11383,by decide⟩ = (⟨29223761,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11383_0_0j0
  · exact n11383_0_0j1
  · exact n11383_0_0j2
  · exact n11383_0_0j3
  · exact n11383_0_0j4
  · exact n11383_0_0j5
  · exact n11383_0_0j6
  · exact n11383_0_0j7
  · exact n11383_0_0j8
  · exact n11383_0_0j9
  · exact n11383_0_0j10
private theorem n11384_0_0j0 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t0
private theorem n11384_0_0j1 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t1
private theorem n11384_0_0j2 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t2
private theorem n11384_0_0j3 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t3
private theorem n11384_0_0j5 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t5
private theorem n11384_0_0j6 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11384_0_0v (fun _ => activeSpan139) n11384_0_0t6
private theorem n11384_0_0j7 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t7
private theorem n11384_0_0j8 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t8
private theorem n11384_0_0j9 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11384_0_0v (by simp) n11384_0_0t9
private theorem n11384_0_0j4 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11384_valid endpointValue11385_valid endpointPass11384_4
private theorem n11384_0_0j10 : SpanFeatureComponent (atomOwner ⟨11384,by decide⟩) 139 (⟨29223761,41943040,by decide,by decide⟩ : ℚ) (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11384_valid endpointValue11385_valid endpointPass11384_10
theorem atomReplay11384 : Numerics.SpanFeatureBounds (atomOwner ⟨11384,by decide⟩) (atomSpan ⟨11384,by decide⟩) (atomLeft ⟨11384,by decide⟩) (atomRight ⟨11384,by decide⟩) := by
  have hs : atomSpan ⟨11384,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11384,by decide⟩ = (⟨29223761,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11384,by decide⟩ = (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11384_0_0j0
  · exact n11384_0_0j1
  · exact n11384_0_0j2
  · exact n11384_0_0j3
  · exact n11384_0_0j4
  · exact n11384_0_0j5
  · exact n11384_0_0j6
  · exact n11384_0_0j7
  · exact n11384_0_0j8
  · exact n11384_0_0j9
  · exact n11384_0_0j10
private theorem n11385_0_0j0 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t0
private theorem n11385_0_0j1 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t1
private theorem n11385_0_0j2 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t2
private theorem n11385_0_0j3 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t3
private theorem n11385_0_0j5 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t5
private theorem n11385_0_0j6 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11385_0_0v (fun _ => activeSpan139) n11385_0_0t6
private theorem n11385_0_0j7 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t7
private theorem n11385_0_0j8 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t8
private theorem n11385_0_0j9 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11385_0_0v (by simp) n11385_0_0t9
private theorem n11385_0_0j4 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11385_valid endpointValue11386_valid endpointPass11385_4
private theorem n11385_0_0j10 : SpanFeatureComponent (atomOwner ⟨11385,by decide⟩) 139 (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) (⟨98632847,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11385_valid endpointValue11386_valid endpointPass11385_10
theorem atomReplay11385 : Numerics.SpanFeatureBounds (atomOwner ⟨11385,by decide⟩) (atomSpan ⟨11385,by decide⟩) (atomLeft ⟨11385,by decide⟩) (atomRight ⟨11385,by decide⟩) := by
  have hs : atomSpan ⟨11385,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11385,by decide⟩ = (⟨31562086229,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11385,by decide⟩ = (⟨98632847,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11385_0_0j0
  · exact n11385_0_0j1
  · exact n11385_0_0j2
  · exact n11385_0_0j3
  · exact n11385_0_0j4
  · exact n11385_0_0j5
  · exact n11385_0_0j6
  · exact n11385_0_0j7
  · exact n11385_0_0j8
  · exact n11385_0_0j9
  · exact n11385_0_0j10
private theorem n11386_0_0j0 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t0
private theorem n11386_0_0j1 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t1
private theorem n11386_0_0j2 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t2
private theorem n11386_0_0j3 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t3
private theorem n11386_0_0j5 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t5
private theorem n11386_0_0j6 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11386_0_0v (fun _ => activeSpan139) n11386_0_0t6
private theorem n11386_0_0j7 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t7
private theorem n11386_0_0j8 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t8
private theorem n11386_0_0j9 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11386_0_0v (by simp) n11386_0_0t9
private theorem n11386_0_0j4 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11386_valid endpointValue11387_valid endpointPass11386_4
private theorem n11386_0_0j10 : SpanFeatureComponent (atomOwner ⟨11386,by decide⟩) 139 (⟨98632847,141557760,by decide,by decide⟩ : ℚ) (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11386_valid endpointValue11387_valid endpointPass11386_10
theorem atomReplay11386 : Numerics.SpanFeatureBounds (atomOwner ⟨11386,by decide⟩) (atomSpan ⟨11386,by decide⟩) (atomLeft ⟨11386,by decide⟩) (atomRight ⟨11386,by decide⟩) := by
  have hs : atomSpan ⟨11386,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11386,by decide⟩ = (⟨98632847,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11386,by decide⟩ = (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11386_0_0j0
  · exact n11386_0_0j1
  · exact n11386_0_0j2
  · exact n11386_0_0j3
  · exact n11386_0_0j4
  · exact n11386_0_0j5
  · exact n11386_0_0j6
  · exact n11386_0_0j7
  · exact n11386_0_0j8
  · exact n11386_0_0j9
  · exact n11386_0_0j10
private theorem n11387_0_0j0 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t0
private theorem n11387_0_0j1 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t1
private theorem n11387_0_0j2 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t2
private theorem n11387_0_0j3 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t3
private theorem n11387_0_0j5 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t5
private theorem n11387_0_0j6 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11387_0_0v (fun _ => activeSpan139) n11387_0_0t6
private theorem n11387_0_0j7 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t7
private theorem n11387_0_0j8 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t8
private theorem n11387_0_0j9 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11387_0_0v (by simp) n11387_0_0t9
private theorem n11387_0_0j4 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11387_valid endpointValue11388_valid endpointPass11387_4
private theorem n11387_0_0j10 : SpanFeatureComponent (atomOwner ⟨11387,by decide⟩) 139 (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11387_valid endpointValue11388_valid endpointPass11387_10
theorem atomReplay11387 : Numerics.SpanFeatureBounds (atomOwner ⟨11387,by decide⟩) (atomSpan ⟨11387,by decide⟩) (atomLeft ⟨11387,by decide⟩) (atomRight ⟨11387,by decide⟩) := by
  have hs : atomSpan ⟨11387,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11387,by decide⟩ = (⟨1168997641,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11387,by decide⟩ = (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11387_0_0j0
  · exact n11387_0_0j1
  · exact n11387_0_0j2
  · exact n11387_0_0j3
  · exact n11387_0_0j4
  · exact n11387_0_0j5
  · exact n11387_0_0j6
  · exact n11387_0_0j7
  · exact n11387_0_0j8
  · exact n11387_0_0j9
  · exact n11387_0_0j10
private theorem n11388_0_0j0 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t0
private theorem n11388_0_0j1 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t1
private theorem n11388_0_0j2 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t2
private theorem n11388_0_0j3 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t3
private theorem n11388_0_0j5 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t5
private theorem n11388_0_0j6 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11388_0_0v (fun _ => activeSpan139) n11388_0_0t6
private theorem n11388_0_0j7 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t7
private theorem n11388_0_0j8 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t8
private theorem n11388_0_0j9 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11388_0_0v (by simp) n11388_0_0t9
private theorem n11388_0_0j4 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11388_valid endpointValue11389_valid endpointPass11388_4
private theorem n11388_0_0j10 : SpanFeatureComponent (atomOwner ⟨11388,by decide⟩) 139 (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11388_valid endpointValue11389_valid endpointPass11388_10
theorem atomReplay11388 : Numerics.SpanFeatureBounds (atomOwner ⟨11388,by decide⟩) (atomSpan ⟨11388,by decide⟩) (atomLeft ⟨11388,by decide⟩) (atomRight ⟨11388,by decide⟩) := by
  have hs : atomSpan ⟨11388,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11388,by decide⟩ = (⟨3945420253,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11388,by decide⟩ = (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11388_0_0j0
  · exact n11388_0_0j1
  · exact n11388_0_0j2
  · exact n11388_0_0j3
  · exact n11388_0_0j4
  · exact n11388_0_0j5
  · exact n11388_0_0j6
  · exact n11388_0_0j7
  · exact n11388_0_0j8
  · exact n11388_0_0j9
  · exact n11388_0_0j10
private theorem n11389_0_0j0 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t0
private theorem n11389_0_0j1 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t1
private theorem n11389_0_0j2 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t2
private theorem n11389_0_0j3 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t3
private theorem n11389_0_0j5 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t5
private theorem n11389_0_0j6 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11389_0_0v (fun _ => activeSpan139) n11389_0_0t6
private theorem n11389_0_0j7 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t7
private theorem n11389_0_0j8 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t8
private theorem n11389_0_0j9 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11389_0_0v (by simp) n11389_0_0t9
private theorem n11389_0_0j4 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11389_valid endpointValue11390_valid endpointPass11389_4
private theorem n11389_0_0j10 : SpanFeatureComponent (atomOwner ⟨11389,by decide⟩) 139 (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) (⟨2283291,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11389_valid endpointValue11390_valid endpointPass11389_10
theorem atomReplay11389 : Numerics.SpanFeatureBounds (atomOwner ⟨11389,by decide⟩) (atomSpan ⟨11389,by decide⟩) (atomLeft ⟨11389,by decide⟩) (atomRight ⟨11389,by decide⟩) := by
  have hs : atomSpan ⟨11389,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11389,by decide⟩ = (⟨6312757637,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11389,by decide⟩ = (⟨2283291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11389_0_0j0
  · exact n11389_0_0j1
  · exact n11389_0_0j2
  · exact n11389_0_0j3
  · exact n11389_0_0j4
  · exact n11389_0_0j5
  · exact n11389_0_0j6
  · exact n11389_0_0j7
  · exact n11389_0_0j8
  · exact n11389_0_0j9
  · exact n11389_0_0j10
private theorem n11390_0_0j0 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t0
private theorem n11390_0_0j1 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t1
private theorem n11390_0_0j2 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t2
private theorem n11390_0_0j3 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t3
private theorem n11390_0_0j5 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t5
private theorem n11390_0_0j6 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11390_0_0v (fun _ => activeSpan139) n11390_0_0t6
private theorem n11390_0_0j7 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t7
private theorem n11390_0_0j8 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t8
private theorem n11390_0_0j9 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11390_0_0v (by simp) n11390_0_0t9
private theorem n11390_0_0j4 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11390_valid endpointValue11391_valid endpointPass11390_4
private theorem n11390_0_0j10 : SpanFeatureComponent (atomOwner ⟨11390,by decide⟩) 139 (⟨2283291,3276800,by decide,by decide⟩ : ℚ) (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11390_valid endpointValue11391_valid endpointPass11390_10
theorem atomReplay11390 : Numerics.SpanFeatureBounds (atomOwner ⟨11390,by decide⟩) (atomSpan ⟨11390,by decide⟩) (atomLeft ⟨11390,by decide⟩) (atomRight ⟨11390,by decide⟩) := by
  have hs : atomSpan ⟨11390,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11390,by decide⟩ = (⟨2283291,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11390,by decide⟩ = (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11390_0_0j0
  · exact n11390_0_0j1
  · exact n11390_0_0j2
  · exact n11390_0_0j3
  · exact n11390_0_0j4
  · exact n11390_0_0j5
  · exact n11390_0_0j6
  · exact n11390_0_0j7
  · exact n11390_0_0j8
  · exact n11390_0_0j9
  · exact n11390_0_0j10
private theorem n11391_0_0j0 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t0
private theorem n11391_0_0j1 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t1
private theorem n11391_0_0j2 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t2
private theorem n11391_0_0j3 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t3
private theorem n11391_0_0j5 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t5
private theorem n11391_0_0j6 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11391_0_0v (fun _ => activeSpan139) n11391_0_0t6
private theorem n11391_0_0j7 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t7
private theorem n11391_0_0j8 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t8
private theorem n11391_0_0j9 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11391_0_0v (by simp) n11391_0_0t9
private theorem n11391_0_0j4 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11391_valid endpointValue11392_valid endpointPass11391_4
private theorem n11391_0_0j10 : SpanFeatureComponent (atomOwner ⟨11391,by decide⟩) 139 (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11391_valid endpointValue11392_valid endpointPass11391_10
theorem atomReplay11391 : Numerics.SpanFeatureBounds (atomOwner ⟨11391,by decide⟩) (atomSpan ⟨11391,by decide⟩) (atomLeft ⟨11391,by decide⟩) (atomRight ⟨11391,by decide⟩) := by
  have hs : atomSpan ⟨11391,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11391,by decide⟩ = (⟨6312928363,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11391,by decide⟩ = (⟨3945633659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11391_0_0j0
  · exact n11391_0_0j1
  · exact n11391_0_0j2
  · exact n11391_0_0j3
  · exact n11391_0_0j4
  · exact n11391_0_0j5
  · exact n11391_0_0j6
  · exact n11391_0_0j7
  · exact n11391_0_0j8
  · exact n11391_0_0j9
  · exact n11391_0_0j10

theorem replayPart355 : CoversIndices AtomReplayed 11360 11392 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11360 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11360
  · intro h
    exact atomReplay11361
  · intro h
    exact atomReplay11362
  · intro h
    exact atomReplay11363
  · intro h
    exact atomReplay11364
  · intro h
    exact atomReplay11365
  · intro h
    exact atomReplay11366
  · intro h
    exact atomReplay11367
  · intro h
    exact atomReplay11368
  · intro h
    exact atomReplay11369
  · intro h
    exact atomReplay11370
  · intro h
    exact atomReplay11371
  · intro h
    exact atomReplay11372
  · intro h
    exact atomReplay11373
  · intro h
    exact atomReplay11374
  · intro h
    exact atomReplay11375
  · intro h
    exact atomReplay11376
  · intro h
    exact atomReplay11377
  · intro h
    exact atomReplay11378
  · intro h
    exact atomReplay11379
  · intro h
    exact atomReplay11380
  · intro h
    exact atomReplay11381
  · intro h
    exact atomReplay11382
  · intro h
    exact atomReplay11383
  · intro h
    exact atomReplay11384
  · intro h
    exact atomReplay11385
  · intro h
    exact atomReplay11386
  · intro h
    exact atomReplay11387
  · intro h
    exact atomReplay11388
  · intro h
    exact atomReplay11389
  · intro h
    exact atomReplay11390
  · intro h
    exact atomReplay11391
end Frankl.CertificateFeature
