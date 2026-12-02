import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part222
import Frankl.CertificateFeatureReplay.Part220
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7104_0_0j0 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t0
private theorem n7104_0_0j1 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t1
private theorem n7104_0_0j2 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t2
private theorem n7104_0_0j3 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t3
private theorem n7104_0_0j5 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t5
private theorem n7104_0_0j6 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7104_0_0v (fun _ => activeSpan131) n7104_0_0t6
private theorem n7104_0_0j7 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t7
private theorem n7104_0_0j8 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t8
private theorem n7104_0_0j9 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7104_0_0v (by simp) n7104_0_0t9
private theorem n7104_0_0j4 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7104_valid endpointValue7105_valid endpointPass7104_4
private theorem n7104_0_0j10 : SpanFeatureComponent (atomOwner ⟨7104,by decide⟩) 131 (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7104_valid endpointValue7105_valid endpointPass7104_10
theorem atomReplay7104 : Numerics.SpanFeatureBounds (atomOwner ⟨7104,by decide⟩) (atomSpan ⟨7104,by decide⟩) (atomLeft ⟨7104,by decide⟩) (atomRight ⟨7104,by decide⟩) := by
  have hs : atomSpan ⟨7104,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7104,by decide⟩ = (⟨1103445673,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7104,by decide⟩ = (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7104_0_0j0
  · exact n7104_0_0j1
  · exact n7104_0_0j2
  · exact n7104_0_0j3
  · exact n7104_0_0j4
  · exact n7104_0_0j5
  · exact n7104_0_0j6
  · exact n7104_0_0j7
  · exact n7104_0_0j8
  · exact n7104_0_0j9
  · exact n7104_0_0j10
private theorem n7105_0_0j0 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t0
private theorem n7105_0_0j1 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t1
private theorem n7105_0_0j2 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t2
private theorem n7105_0_0j3 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t3
private theorem n7105_0_0j5 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t5
private theorem n7105_0_0j6 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7105_0_0v (fun _ => activeSpan131) n7105_0_0t6
private theorem n7105_0_0j7 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t7
private theorem n7105_0_0j8 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t8
private theorem n7105_0_0j9 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7105_0_0v (by simp) n7105_0_0t9
private theorem n7105_0_0j4 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7105_valid endpointValue7106_valid endpointPass7105_4
private theorem n7105_0_0j10 : SpanFeatureComponent (atomOwner ⟨7105,by decide⟩) 131 (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7105_valid endpointValue7106_valid endpointPass7105_10
theorem atomReplay7105 : Numerics.SpanFeatureBounds (atomOwner ⟨7105,by decide⟩) (atomSpan ⟨7105,by decide⟩) (atomLeft ⟨7105,by decide⟩) (atomRight ⟨7105,by decide⟩) := by
  have hs : atomSpan ⟨7105,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7105,by decide⟩ = (⟨3724184269,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7105,by decide⟩ = (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7105_0_0j0
  · exact n7105_0_0j1
  · exact n7105_0_0j2
  · exact n7105_0_0j3
  · exact n7105_0_0j4
  · exact n7105_0_0j5
  · exact n7105_0_0j6
  · exact n7105_0_0j7
  · exact n7105_0_0j8
  · exact n7105_0_0j9
  · exact n7105_0_0j10
private theorem n7106_0_0j0 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t0
private theorem n7106_0_0j1 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t1
private theorem n7106_0_0j2 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t2
private theorem n7106_0_0j3 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t3
private theorem n7106_0_0j5 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t5
private theorem n7106_0_0j6 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7106_0_0v (fun _ => activeSpan131) n7106_0_0t6
private theorem n7106_0_0j7 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t7
private theorem n7106_0_0j8 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t8
private theorem n7106_0_0j9 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7106_0_0v (by simp) n7106_0_0t9
private theorem n7106_0_0j4 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7106_valid endpointValue7107_valid endpointPass7106_4
private theorem n7106_0_0j10 : SpanFeatureComponent (atomOwner ⟨7106,by decide⟩) 131 (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) (⟨2155263,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7106_valid endpointValue7107_valid endpointPass7106_10
theorem atomReplay7106 : Numerics.SpanFeatureBounds (atomOwner ⟨7106,by decide⟩) (atomSpan ⟨7106,by decide⟩) (atomLeft ⟨7106,by decide⟩) (atomRight ⟨7106,by decide⟩) := by
  have hs : atomSpan ⟨7106,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7106,by decide⟩ = (⟨29793915001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7106,by decide⟩ = (⟨2155263,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7106_0_0j0
  · exact n7106_0_0j1
  · exact n7106_0_0j2
  · exact n7106_0_0j3
  · exact n7106_0_0j4
  · exact n7106_0_0j5
  · exact n7106_0_0j6
  · exact n7106_0_0j7
  · exact n7106_0_0j8
  · exact n7106_0_0j9
  · exact n7106_0_0j10
private theorem n7107_0_0j0 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t0
private theorem n7107_0_0j1 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t1
private theorem n7107_0_0j2 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t2
private theorem n7107_0_0j3 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t3
private theorem n7107_0_0j5 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t5
private theorem n7107_0_0j6 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7107_0_0v (fun _ => activeSpan131) n7107_0_0t6
private theorem n7107_0_0j7 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t7
private theorem n7107_0_0j8 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t8
private theorem n7107_0_0j9 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7107_0_0v (by simp) n7107_0_0t9
private theorem n7107_0_0j4 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7107_valid endpointValue7108_valid endpointPass7107_4
private theorem n7107_0_0j10 : SpanFeatureComponent (atomOwner ⟨7107,by decide⟩) 131 (⟨2155263,3276800,by decide,by decide⟩ : ℚ) (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7107_valid endpointValue7108_valid endpointPass7107_10
theorem atomReplay7107 : Numerics.SpanFeatureBounds (atomOwner ⟨7107,by decide⟩) (atomSpan ⟨7107,by decide⟩) (atomLeft ⟨7107,by decide⟩) (atomRight ⟨7107,by decide⟩) := by
  have hs : atomSpan ⟨7107,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7107,by decide⟩ = (⟨2155263,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7107,by decide⟩ = (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7107_0_0j0
  · exact n7107_0_0j1
  · exact n7107_0_0j2
  · exact n7107_0_0j3
  · exact n7107_0_0j4
  · exact n7107_0_0j5
  · exact n7107_0_0j6
  · exact n7107_0_0j7
  · exact n7107_0_0j8
  · exact n7107_0_0j9
  · exact n7107_0_0j10
private theorem n7108_0_0j0 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t0
private theorem n7108_0_0j1 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t1
private theorem n7108_0_0j2 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t2
private theorem n7108_0_0j3 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t3
private theorem n7108_0_0j5 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t5
private theorem n7108_0_0j6 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7108_0_0v (fun _ => activeSpan131) n7108_0_0t6
private theorem n7108_0_0j7 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t7
private theorem n7108_0_0j8 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t8
private theorem n7108_0_0j9 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7108_0_0v (by simp) n7108_0_0t9
private theorem n7108_0_0j4 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7108_valid endpointValue7109_valid endpointPass7108_4
private theorem n7108_0_0j10 : SpanFeatureComponent (atomOwner ⟨7108,by decide⟩) 131 (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7108_valid endpointValue7109_valid endpointPass7108_10
theorem atomReplay7108 : Numerics.SpanFeatureBounds (atomOwner ⟨7108,by decide⟩) (atomSpan ⟨7108,by decide⟩) (atomLeft ⟨7108,by decide⟩) (atomRight ⟨7108,by decide⟩) := by
  have hs : atomSpan ⟨7108,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7108,by decide⟩ = (⟨29794796279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7108,by decide⟩ = (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7108_0_0j0
  · exact n7108_0_0j1
  · exact n7108_0_0j2
  · exact n7108_0_0j3
  · exact n7108_0_0j4
  · exact n7108_0_0j5
  · exact n7108_0_0j6
  · exact n7108_0_0j7
  · exact n7108_0_0j8
  · exact n7108_0_0j9
  · exact n7108_0_0j10
private theorem n7109_0_0j0 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t0
private theorem n7109_0_0j1 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t1
private theorem n7109_0_0j2 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t2
private theorem n7109_0_0j3 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t3
private theorem n7109_0_0j5 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t5
private theorem n7109_0_0j6 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7109_0_0v (fun _ => activeSpan131) n7109_0_0t6
private theorem n7109_0_0j7 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t7
private theorem n7109_0_0j8 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t8
private theorem n7109_0_0j9 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7109_0_0v (by simp) n7109_0_0t9
private theorem n7109_0_0j4 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7109_valid endpointValue7110_valid endpointPass7109_4
private theorem n7109_0_0j10 : SpanFeatureComponent (atomOwner ⟨7109,by decide⟩) 131 (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7109_valid endpointValue7110_valid endpointPass7109_10
theorem atomReplay7109 : Numerics.SpanFeatureBounds (atomOwner ⟨7109,by decide⟩) (atomSpan ⟨7109,by decide⟩) (atomLeft ⟨7109,by decide⟩) (atomRight ⟨7109,by decide⟩) := by
  have hs : atomSpan ⟨7109,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7109,by decide⟩ = (⟨3724404587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7109,by decide⟩ = (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7109_0_0j0
  · exact n7109_0_0j1
  · exact n7109_0_0j2
  · exact n7109_0_0j3
  · exact n7109_0_0j4
  · exact n7109_0_0j5
  · exact n7109_0_0j6
  · exact n7109_0_0j7
  · exact n7109_0_0j8
  · exact n7109_0_0j9
  · exact n7109_0_0j10
private theorem n7110_0_0j0 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t0
private theorem n7110_0_0j1 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t1
private theorem n7110_0_0j2 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t2
private theorem n7110_0_0j3 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t3
private theorem n7110_0_0j5 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t5
private theorem n7110_0_0j6 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7110_0_0v (fun _ => activeSpan131) n7110_0_0t6
private theorem n7110_0_0j7 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t7
private theorem n7110_0_0j8 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t8
private theorem n7110_0_0j9 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7110_0_0v (by simp) n7110_0_0t9
private theorem n7110_0_0j4 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7110_valid endpointValue7111_valid endpointPass7110_4
private theorem n7110_0_0j10 : SpanFeatureComponent (atomOwner ⟨7110,by decide⟩) 131 (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) (⟨465564329,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7110_valid endpointValue7111_valid endpointPass7110_10
theorem atomReplay7110 : Numerics.SpanFeatureBounds (atomOwner ⟨7110,by decide⟩) (atomSpan ⟨7110,by decide⟩) (atomLeft ⟨7110,by decide⟩) (atomRight ⟨7110,by decide⟩) := by
  have hs : atomSpan ⟨7110,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7110,by decide⟩ = (⟨1103543591,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7110,by decide⟩ = (⟨465564329,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7110_0_0j0
  · exact n7110_0_0j1
  · exact n7110_0_0j2
  · exact n7110_0_0j3
  · exact n7110_0_0j4
  · exact n7110_0_0j5
  · exact n7110_0_0j6
  · exact n7110_0_0j7
  · exact n7110_0_0j8
  · exact n7110_0_0j9
  · exact n7110_0_0j10
private theorem n7111_0_0j0 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t0
private theorem n7111_0_0j1 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t1
private theorem n7111_0_0j2 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t2
private theorem n7111_0_0j3 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t3
private theorem n7111_0_0j5 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t5
private theorem n7111_0_0j6 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7111_0_0v (fun _ => activeSpan131) n7111_0_0t6
private theorem n7111_0_0j7 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t7
private theorem n7111_0_0j8 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t8
private theorem n7111_0_0j9 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7111_0_0v (by simp) n7111_0_0t9
private theorem n7111_0_0j4 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7111_valid endpointValue7112_valid endpointPass7111_4
private theorem n7111_0_0j10 : SpanFeatureComponent (atomOwner ⟨7111,by decide⟩) 131 (⟨465564329,707788800,by decide,by decide⟩ : ℚ) (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7111_valid endpointValue7112_valid endpointPass7111_10
theorem atomReplay7111 : Numerics.SpanFeatureBounds (atomOwner ⟨7111,by decide⟩) (atomSpan ⟨7111,by decide⟩) (atomLeft ⟨7111,by decide⟩) (atomRight ⟨7111,by decide⟩) := by
  have hs : atomSpan ⟨7111,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7111,by decide⟩ = (⟨465564329,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7111,by decide⟩ = (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7111_0_0j0
  · exact n7111_0_0j1
  · exact n7111_0_0j2
  · exact n7111_0_0j3
  · exact n7111_0_0j4
  · exact n7111_0_0j5
  · exact n7111_0_0j6
  · exact n7111_0_0j7
  · exact n7111_0_0j8
  · exact n7111_0_0j9
  · exact n7111_0_0j10
private theorem n7112_0_0j0 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t0
private theorem n7112_0_0j1 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t1
private theorem n7112_0_0j2 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t2
private theorem n7112_0_0j3 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t3
private theorem n7112_0_0j5 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t5
private theorem n7112_0_0j6 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7112_0_0v (fun _ => activeSpan131) n7112_0_0t6
private theorem n7112_0_0j7 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t7
private theorem n7112_0_0j8 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t8
private theorem n7112_0_0j9 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7112_0_0v (by simp) n7112_0_0t9
private theorem n7112_0_0j4 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7112_valid endpointValue7113_valid endpointPass7112_4
private theorem n7112_0_0j10 : SpanFeatureComponent (atomOwner ⟨7112,by decide⟩) 131 (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) (⟨137949059,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7112_valid endpointValue7113_valid endpointPass7112_10
theorem atomReplay7112 : Numerics.SpanFeatureBounds (atomOwner ⟨7112,by decide⟩) (atomSpan ⟨7112,by decide⟩) (atomLeft ⟨7112,by decide⟩) (atomRight ⟨7112,by decide⟩) := by
  have hs : atomSpan ⟨7112,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7112,by decide⟩ = (⟨29796556987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7112,by decide⟩ = (⟨137949059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7112_0_0j0
  · exact n7112_0_0j1
  · exact n7112_0_0j2
  · exact n7112_0_0j3
  · exact n7112_0_0j4
  · exact n7112_0_0j5
  · exact n7112_0_0j6
  · exact n7112_0_0j7
  · exact n7112_0_0j8
  · exact n7112_0_0j9
  · exact n7112_0_0j10
private theorem n7113_0_0j0 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t0
private theorem n7113_0_0j1 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t1
private theorem n7113_0_0j2 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t2
private theorem n7113_0_0j3 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t3
private theorem n7113_0_0j5 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t5
private theorem n7113_0_0j6 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7113_0_0v (fun _ => activeSpan131) n7113_0_0t6
private theorem n7113_0_0j7 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t7
private theorem n7113_0_0j8 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t8
private theorem n7113_0_0j9 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7113_0_0v (by simp) n7113_0_0t9
private theorem n7113_0_0j4 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7113_valid endpointValue7114_valid endpointPass7113_4
private theorem n7113_0_0j10 : SpanFeatureComponent (atomOwner ⟨7113,by decide⟩) 131 (⟨137949059,209715200,by decide,by decide⟩ : ℚ) (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7113_valid endpointValue7114_valid endpointPass7113_10
theorem atomReplay7113 : Numerics.SpanFeatureBounds (atomOwner ⟨7113,by decide⟩) (atomSpan ⟨7113,by decide⟩) (atomLeft ⟨7113,by decide⟩) (atomRight ⟨7113,by decide⟩) := by
  have hs : atomSpan ⟨7113,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7113,by decide⟩ = (⟨137949059,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7113,by decide⟩ = (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7113_0_0j0
  · exact n7113_0_0j1
  · exact n7113_0_0j2
  · exact n7113_0_0j3
  · exact n7113_0_0j4
  · exact n7113_0_0j5
  · exact n7113_0_0j6
  · exact n7113_0_0j7
  · exact n7113_0_0j8
  · exact n7113_0_0j9
  · exact n7113_0_0j10
private theorem n7114_0_0j0 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t0
private theorem n7114_0_0j1 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t1
private theorem n7114_0_0j2 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t2
private theorem n7114_0_0j3 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t3
private theorem n7114_0_0j5 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t5
private theorem n7114_0_0j6 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7114_0_0v (fun _ => activeSpan131) n7114_0_0t6
private theorem n7114_0_0j7 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t7
private theorem n7114_0_0j8 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t8
private theorem n7114_0_0j9 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7114_0_0v (by simp) n7114_0_0t9
private theorem n7114_0_0j4 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7114_valid endpointValue7115_valid endpointPass7114_4
private theorem n7114_0_0j10 : SpanFeatureComponent (atomOwner ⟨7114,by decide⟩) 131 (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) (⟨909359,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7114_valid endpointValue7115_valid endpointPass7114_10
theorem atomReplay7114 : Numerics.SpanFeatureBounds (atomOwner ⟨7114,by decide⟩) (atomSpan ⟨7114,by decide⟩) (atomLeft ⟨7114,by decide⟩) (atomRight ⟨7114,by decide⟩) := by
  have hs : atomSpan ⟨7114,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7114,by decide⟩ = (⟨29797436321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7114,by decide⟩ = (⟨909359,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7114_0_0j0
  · exact n7114_0_0j1
  · exact n7114_0_0j2
  · exact n7114_0_0j3
  · exact n7114_0_0j4
  · exact n7114_0_0j5
  · exact n7114_0_0j6
  · exact n7114_0_0j7
  · exact n7114_0_0j8
  · exact n7114_0_0j9
  · exact n7114_0_0j10
private theorem n7115_0_0j0 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t0
private theorem n7115_0_0j1 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t1
private theorem n7115_0_0j2 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t2
private theorem n7115_0_0j3 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t3
private theorem n7115_0_0j5 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t5
private theorem n7115_0_0j6 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7115_0_0v (fun _ => activeSpan131) n7115_0_0t6
private theorem n7115_0_0j7 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t7
private theorem n7115_0_0j8 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t8
private theorem n7115_0_0j9 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7115_0_0v (by simp) n7115_0_0t9
private theorem n7115_0_0j4 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7115_valid endpointValue7116_valid endpointPass7115_4
private theorem n7115_0_0j10 : SpanFeatureComponent (atomOwner ⟨7115,by decide⟩) 131 (⟨909359,1382400,by decide,by decide⟩ : ℚ) (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7115_valid endpointValue7116_valid endpointPass7115_10
theorem atomReplay7115 : Numerics.SpanFeatureBounds (atomOwner ⟨7115,by decide⟩) (atomSpan ⟨7115,by decide⟩) (atomLeft ⟨7115,by decide⟩) (atomRight ⟨7115,by decide⟩) := by
  have hs : atomSpan ⟨7115,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7115,by decide⟩ = (⟨909359,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7115,by decide⟩ = (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7115_0_0j0
  · exact n7115_0_0j1
  · exact n7115_0_0j2
  · exact n7115_0_0j3
  · exact n7115_0_0j4
  · exact n7115_0_0j5
  · exact n7115_0_0j6
  · exact n7115_0_0j7
  · exact n7115_0_0j8
  · exact n7115_0_0j9
  · exact n7115_0_0j10
private theorem n7116_0_0j0 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t0
private theorem n7116_0_0j1 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t1
private theorem n7116_0_0j2 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t2
private theorem n7116_0_0j3 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t3
private theorem n7116_0_0j5 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t5
private theorem n7116_0_0j6 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7116_0_0v (fun _ => activeSpan131) n7116_0_0t6
private theorem n7116_0_0j7 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t7
private theorem n7116_0_0j8 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t8
private theorem n7116_0_0j9 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7116_0_0v (by simp) n7116_0_0t9
private theorem n7116_0_0j4 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7116_valid endpointValue7117_valid endpointPass7116_4
private theorem n7116_0_0j10 : SpanFeatureComponent (atomOwner ⟨7116,by decide⟩) 131 (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7116_valid endpointValue7117_valid endpointPass7116_10
theorem atomReplay7116 : Numerics.SpanFeatureBounds (atomOwner ⟨7116,by decide⟩) (atomSpan ⟨7116,by decide⟩) (atomLeft ⟨7116,by decide⟩) (atomRight ⟨7116,by decide⟩) := by
  have hs : atomSpan ⟨7116,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7116,by decide⟩ = (⟨1103641293,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7116,by decide⟩ = (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7116_0_0j0
  · exact n7116_0_0j1
  · exact n7116_0_0j2
  · exact n7116_0_0j3
  · exact n7116_0_0j4
  · exact n7116_0_0j5
  · exact n7116_0_0j6
  · exact n7116_0_0j7
  · exact n7116_0_0j8
  · exact n7116_0_0j9
  · exact n7116_0_0j10
private theorem n7117_0_0j0 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t0
private theorem n7117_0_0j1 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t1
private theorem n7117_0_0j2 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t2
private theorem n7117_0_0j3 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t3
private theorem n7117_0_0j5 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t5
private theorem n7117_0_0j6 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7117_0_0v (fun _ => activeSpan131) n7117_0_0t6
private theorem n7117_0_0j7 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t7
private theorem n7117_0_0j8 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t8
private theorem n7117_0_0j9 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7117_0_0v (by simp) n7117_0_0t9
private theorem n7117_0_0j4 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7117_valid endpointValue7118_valid endpointPass7117_4
private theorem n7117_0_0j10 : SpanFeatureComponent (atomOwner ⟨7117,by decide⟩) 131 (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7117_valid endpointValue7118_valid endpointPass7117_10
theorem atomReplay7117 : Numerics.SpanFeatureBounds (atomOwner ⟨7117,by decide⟩) (atomSpan ⟨7117,by decide⟩) (atomLeft ⟨7117,by decide⟩) (atomRight ⟨7117,by decide⟩) := by
  have hs : atomSpan ⟨7117,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7117,by decide⟩ = (⟨3724844239,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7117,by decide⟩ = (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7117_0_0j0
  · exact n7117_0_0j1
  · exact n7117_0_0j2
  · exact n7117_0_0j3
  · exact n7117_0_0j4
  · exact n7117_0_0j5
  · exact n7117_0_0j6
  · exact n7117_0_0j7
  · exact n7117_0_0j8
  · exact n7117_0_0j9
  · exact n7117_0_0j10
private theorem n7118_0_0j0 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t0
private theorem n7118_0_0j1 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t1
private theorem n7118_0_0j2 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t2
private theorem n7118_0_0j3 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t3
private theorem n7118_0_0j5 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t5
private theorem n7118_0_0j6 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7118_0_0v (fun _ => activeSpan131) n7118_0_0t6
private theorem n7118_0_0j7 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t7
private theorem n7118_0_0j8 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t8
private theorem n7118_0_0j9 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7118_0_0v (by simp) n7118_0_0t9
private theorem n7118_0_0j4 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7118_valid endpointValue7119_valid endpointPass7118_4
private theorem n7118_0_0j10 : SpanFeatureComponent (atomOwner ⟨7118,by decide⟩) 131 (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) (⟨17245157,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7118_valid endpointValue7119_valid endpointPass7118_10
theorem atomReplay7118 : Numerics.SpanFeatureBounds (atomOwner ⟨7118,by decide⟩) (atomSpan ⟨7118,by decide⟩) (atomLeft ⟨7118,by decide⟩) (atomRight ⟨7118,by decide⟩) := by
  have hs : atomSpan ⟨7118,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7118,by decide⟩ = (⟨29799192709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7118,by decide⟩ = (⟨17245157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7118_0_0j0
  · exact n7118_0_0j1
  · exact n7118_0_0j2
  · exact n7118_0_0j3
  · exact n7118_0_0j4
  · exact n7118_0_0j5
  · exact n7118_0_0j6
  · exact n7118_0_0j7
  · exact n7118_0_0j8
  · exact n7118_0_0j9
  · exact n7118_0_0j10
private theorem n7119_0_0j0 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t0
private theorem n7119_0_0j1 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t1
private theorem n7119_0_0j2 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t2
private theorem n7119_0_0j3 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t3
private theorem n7119_0_0j5 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t5
private theorem n7119_0_0j6 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7119_0_0v (fun _ => activeSpan131) n7119_0_0t6
private theorem n7119_0_0j7 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t7
private theorem n7119_0_0j8 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t8
private theorem n7119_0_0j9 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7119_0_0v (by simp) n7119_0_0t9
private theorem n7119_0_0j4 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7119_valid endpointValue7120_valid endpointPass7119_4
private theorem n7119_0_0j10 : SpanFeatureComponent (atomOwner ⟨7119,by decide⟩) 131 (⟨17245157,26214400,by decide,by decide⟩ : ℚ) (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7119_valid endpointValue7120_valid endpointPass7119_10
theorem atomReplay7119 : Numerics.SpanFeatureBounds (atomOwner ⟨7119,by decide⟩) (atomSpan ⟨7119,by decide⟩) (atomLeft ⟨7119,by decide⟩) (atomRight ⟨7119,by decide⟩) := by
  have hs : atomSpan ⟨7119,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7119,by decide⟩ = (⟨17245157,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7119,by decide⟩ = (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7119_0_0j0
  · exact n7119_0_0j1
  · exact n7119_0_0j2
  · exact n7119_0_0j3
  · exact n7119_0_0j4
  · exact n7119_0_0j5
  · exact n7119_0_0j6
  · exact n7119_0_0j7
  · exact n7119_0_0j8
  · exact n7119_0_0j9
  · exact n7119_0_0j10
private theorem n7120_0_0j0 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t0
private theorem n7120_0_0j1 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t1
private theorem n7120_0_0j2 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t2
private theorem n7120_0_0j3 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t3
private theorem n7120_0_0j5 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t5
private theorem n7120_0_0j6 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7120_0_0v (fun _ => activeSpan131) n7120_0_0t6
private theorem n7120_0_0j7 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t7
private theorem n7120_0_0j8 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t8
private theorem n7120_0_0j9 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7120_0_0v (by simp) n7120_0_0t9
private theorem n7120_0_0j4 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7120_valid endpointValue7121_valid endpointPass7120_4
private theorem n7120_0_0j10 : SpanFeatureComponent (atomOwner ⟨7120,by decide⟩) 131 (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7120_valid endpointValue7121_valid endpointPass7120_10
theorem atomReplay7120 : Numerics.SpanFeatureBounds (atomOwner ⟨7120,by decide⟩) (atomSpan ⟨7120,by decide⟩) (atomLeft ⟨7120,by decide⟩) (atomRight ⟨7120,by decide⟩) := by
  have hs : atomSpan ⟨7120,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7120,by decide⟩ = (⟨29800069667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7120,by decide⟩ = (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7120_0_0j0
  · exact n7120_0_0j1
  · exact n7120_0_0j2
  · exact n7120_0_0j3
  · exact n7120_0_0j4
  · exact n7120_0_0j5
  · exact n7120_0_0j6
  · exact n7120_0_0j7
  · exact n7120_0_0j8
  · exact n7120_0_0j9
  · exact n7120_0_0j10
private theorem n7121_0_0j0 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t0
private theorem n7121_0_0j1 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t1
private theorem n7121_0_0j2 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t2
private theorem n7121_0_0j3 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t3
private theorem n7121_0_0j5 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t5
private theorem n7121_0_0j6 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7121_0_0v (fun _ => activeSpan131) n7121_0_0t6
private theorem n7121_0_0j7 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t7
private theorem n7121_0_0j8 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t8
private theorem n7121_0_0j9 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7121_0_0v (by simp) n7121_0_0t9
private theorem n7121_0_0j4 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7121_valid endpointValue7122_valid endpointPass7121_4
private theorem n7121_0_0j10 : SpanFeatureComponent (atomOwner ⟨7121,by decide⟩) 131 (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7121_valid endpointValue7122_valid endpointPass7121_10
theorem atomReplay7121 : Numerics.SpanFeatureBounds (atomOwner ⟨7121,by decide⟩) (atomSpan ⟨7121,by decide⟩) (atomLeft ⟨7121,by decide⟩) (atomRight ⟨7121,by decide⟩) := by
  have hs : atomSpan ⟨7121,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7121,by decide⟩ = (⟨3725063477,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7121,by decide⟩ = (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7121_0_0j0
  · exact n7121_0_0j1
  · exact n7121_0_0j2
  · exact n7121_0_0j3
  · exact n7121_0_0j4
  · exact n7121_0_0j5
  · exact n7121_0_0j6
  · exact n7121_0_0j7
  · exact n7121_0_0j8
  · exact n7121_0_0j9
  · exact n7121_0_0j10
private theorem n7122_0_0j0 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t0
private theorem n7122_0_0j1 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t1
private theorem n7122_0_0j2 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t2
private theorem n7122_0_0j3 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t3
private theorem n7122_0_0j5 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t5
private theorem n7122_0_0j6 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7122_0_0v (fun _ => activeSpan131) n7122_0_0t6
private theorem n7122_0_0j7 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t7
private theorem n7122_0_0j8 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t8
private theorem n7122_0_0j9 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7122_0_0v (by simp) n7122_0_0t9
private theorem n7122_0_0j4 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7122_valid endpointValue7123_valid endpointPass7122_4
private theorem n7122_0_0j10 : SpanFeatureComponent (atomOwner ⟨7122,by decide⟩) 131 (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) (⟨58205827,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7122_valid endpointValue7123_valid endpointPass7122_10
theorem atomReplay7122 : Numerics.SpanFeatureBounds (atomOwner ⟨7122,by decide⟩) (atomSpan ⟨7122,by decide⟩) (atomLeft ⟨7122,by decide⟩) (atomRight ⟨7122,by decide⟩) := by
  have hs : atomSpan ⟨7122,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7122,by decide⟩ = (⟨1103738731,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7122,by decide⟩ = (⟨58205827,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7122_0_0j0
  · exact n7122_0_0j1
  · exact n7122_0_0j2
  · exact n7122_0_0j3
  · exact n7122_0_0j4
  · exact n7122_0_0j5
  · exact n7122_0_0j6
  · exact n7122_0_0j7
  · exact n7122_0_0j8
  · exact n7122_0_0j9
  · exact n7122_0_0j10
private theorem n7123_0_0j0 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t0
private theorem n7123_0_0j1 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t1
private theorem n7123_0_0j2 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t2
private theorem n7123_0_0j3 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t3
private theorem n7123_0_0j5 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t5
private theorem n7123_0_0j6 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7123_0_0v (fun _ => activeSpan131) n7123_0_0t6
private theorem n7123_0_0j7 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t7
private theorem n7123_0_0j8 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t8
private theorem n7123_0_0j9 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7123_0_0v (by simp) n7123_0_0t9
private theorem n7123_0_0j4 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7123_valid endpointValue7124_valid endpointPass7123_4
private theorem n7123_0_0j10 : SpanFeatureComponent (atomOwner ⟨7123,by decide⟩) 131 (⟨58205827,88473600,by decide,by decide⟩ : ℚ) (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7123_valid endpointValue7124_valid endpointPass7123_10
theorem atomReplay7123 : Numerics.SpanFeatureBounds (atomOwner ⟨7123,by decide⟩) (atomSpan ⟨7123,by decide⟩) (atomLeft ⟨7123,by decide⟩) (atomRight ⟨7123,by decide⟩) := by
  have hs : atomSpan ⟨7123,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7123,by decide⟩ = (⟨58205827,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7123,by decide⟩ = (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7123_0_0j0
  · exact n7123_0_0j1
  · exact n7123_0_0j2
  · exact n7123_0_0j3
  · exact n7123_0_0j4
  · exact n7123_0_0j5
  · exact n7123_0_0j6
  · exact n7123_0_0j7
  · exact n7123_0_0j8
  · exact n7123_0_0j9
  · exact n7123_0_0j10
private theorem n7124_0_0j0 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t0
private theorem n7124_0_0j1 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t1
private theorem n7124_0_0j2 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t2
private theorem n7124_0_0j3 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t3
private theorem n7124_0_0j5 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t5
private theorem n7124_0_0j6 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7124_0_0v (fun _ => activeSpan131) n7124_0_0t6
private theorem n7124_0_0j7 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t7
private theorem n7124_0_0j8 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t8
private theorem n7124_0_0j9 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7124_0_0v (by simp) n7124_0_0t9
private theorem n7124_0_0j4 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7124_valid endpointValue7125_valid endpointPass7124_4
private theorem n7124_0_0j10 : SpanFeatureComponent (atomOwner ⟨7124,by decide⟩) 131 (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) (⟨137973417,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7124_valid endpointValue7125_valid endpointPass7124_10
theorem atomReplay7124 : Numerics.SpanFeatureBounds (atomOwner ⟨7124,by decide⟩) (atomSpan ⟨7124,by decide⟩) (atomLeft ⟨7124,by decide⟩) (atomRight ⟨7124,by decide⟩) := by
  have hs : atomSpan ⟨7124,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7124,by decide⟩ = (⟨29801820871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7124,by decide⟩ = (⟨137973417,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7124_0_0j0
  · exact n7124_0_0j1
  · exact n7124_0_0j2
  · exact n7124_0_0j3
  · exact n7124_0_0j4
  · exact n7124_0_0j5
  · exact n7124_0_0j6
  · exact n7124_0_0j7
  · exact n7124_0_0j8
  · exact n7124_0_0j9
  · exact n7124_0_0j10
private theorem n7125_0_0j0 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t0
private theorem n7125_0_0j1 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t1
private theorem n7125_0_0j2 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t2
private theorem n7125_0_0j3 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t3
private theorem n7125_0_0j5 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t5
private theorem n7125_0_0j6 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7125_0_0v (fun _ => activeSpan131) n7125_0_0t6
private theorem n7125_0_0j7 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t7
private theorem n7125_0_0j8 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t8
private theorem n7125_0_0j9 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7125_0_0v (by simp) n7125_0_0t9
private theorem n7125_0_0j4 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7125_valid endpointValue7126_valid endpointPass7125_4
private theorem n7125_0_0j10 : SpanFeatureComponent (atomOwner ⟨7125,by decide⟩) 131 (⟨137973417,209715200,by decide,by decide⟩ : ℚ) (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7125_valid endpointValue7126_valid endpointPass7125_10
theorem atomReplay7125 : Numerics.SpanFeatureBounds (atomOwner ⟨7125,by decide⟩) (atomSpan ⟨7125,by decide⟩) (atomLeft ⟨7125,by decide⟩) (atomRight ⟨7125,by decide⟩) := by
  have hs : atomSpan ⟨7125,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7125,by decide⟩ = (⟨137973417,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7125,by decide⟩ = (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7125_0_0j0
  · exact n7125_0_0j1
  · exact n7125_0_0j2
  · exact n7125_0_0j3
  · exact n7125_0_0j4
  · exact n7125_0_0j5
  · exact n7125_0_0j6
  · exact n7125_0_0j7
  · exact n7125_0_0j8
  · exact n7125_0_0j9
  · exact n7125_0_0j10
private theorem n7126_0_0j0 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t0
private theorem n7126_0_0j1 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t1
private theorem n7126_0_0j2 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t2
private theorem n7126_0_0j3 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t3
private theorem n7126_0_0j5 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t5
private theorem n7126_0_0j6 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7126_0_0v (fun _ => activeSpan131) n7126_0_0t6
private theorem n7126_0_0j7 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t7
private theorem n7126_0_0j8 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t8
private theorem n7126_0_0j9 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7126_0_0v (by simp) n7126_0_0t9
private theorem n7126_0_0j4 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7126_valid endpointValue7127_valid endpointPass7126_4
private theorem n7126_0_0j10 : SpanFeatureComponent (atomOwner ⟨7126,by decide⟩) 131 (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) (⟨465673933,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7126_valid endpointValue7127_valid endpointPass7126_10
theorem atomReplay7126 : Numerics.SpanFeatureBounds (atomOwner ⟨7126,by decide⟩) (atomSpan ⟨7126,by decide⟩) (atomLeft ⟨7126,by decide⟩) (atomRight ⟨7126,by decide⟩) := by
  have hs : atomSpan ⟨7126,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7126,by decide⟩ = (⟨29802695021,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7126,by decide⟩ = (⟨465673933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7126_0_0j0
  · exact n7126_0_0j1
  · exact n7126_0_0j2
  · exact n7126_0_0j3
  · exact n7126_0_0j4
  · exact n7126_0_0j5
  · exact n7126_0_0j6
  · exact n7126_0_0j7
  · exact n7126_0_0j8
  · exact n7126_0_0j9
  · exact n7126_0_0j10
private theorem n7127_0_0j0 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t0
private theorem n7127_0_0j1 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t1
private theorem n7127_0_0j2 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t2
private theorem n7127_0_0j3 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t3
private theorem n7127_0_0j5 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t5
private theorem n7127_0_0j6 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7127_0_0v (fun _ => activeSpan131) n7127_0_0t6
private theorem n7127_0_0j7 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t7
private theorem n7127_0_0j8 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t8
private theorem n7127_0_0j9 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7127_0_0v (by simp) n7127_0_0t9
private theorem n7127_0_0j4 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7127_valid endpointValue7128_valid endpointPass7127_4
private theorem n7127_0_0j10 : SpanFeatureComponent (atomOwner ⟨7127,by decide⟩) 131 (⟨465673933,707788800,by decide,by decide⟩ : ℚ) (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7127_valid endpointValue7128_valid endpointPass7127_10
theorem atomReplay7127 : Numerics.SpanFeatureBounds (atomOwner ⟨7127,by decide⟩) (atomSpan ⟨7127,by decide⟩) (atomLeft ⟨7127,by decide⟩) (atomRight ⟨7127,by decide⟩) := by
  have hs : atomSpan ⟨7127,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7127,by decide⟩ = (⟨465673933,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7127,by decide⟩ = (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7127_0_0j0
  · exact n7127_0_0j1
  · exact n7127_0_0j2
  · exact n7127_0_0j3
  · exact n7127_0_0j4
  · exact n7127_0_0j5
  · exact n7127_0_0j6
  · exact n7127_0_0j7
  · exact n7127_0_0j8
  · exact n7127_0_0j9
  · exact n7127_0_0j10
private theorem n7128_0_0j0 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t0
private theorem n7128_0_0j1 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t1
private theorem n7128_0_0j2 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t2
private theorem n7128_0_0j3 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t3
private theorem n7128_0_0j5 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t5
private theorem n7128_0_0j6 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7128_0_0v (fun _ => activeSpan131) n7128_0_0t6
private theorem n7128_0_0j7 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t7
private theorem n7128_0_0j8 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t8
private theorem n7128_0_0j9 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7128_0_0v (by simp) n7128_0_0t9
private theorem n7128_0_0j4 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7128_valid endpointValue7129_valid endpointPass7128_4
private theorem n7128_0_0j10 : SpanFeatureComponent (atomOwner ⟨7128,by decide⟩) 131 (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7128_valid endpointValue7129_valid endpointPass7128_10
theorem atomReplay7128 : Numerics.SpanFeatureBounds (atomOwner ⟨7128,by decide⟩) (atomSpan ⟨7128,by decide⟩) (atomLeft ⟨7128,by decide⟩) (atomRight ⟨7128,by decide⟩) := by
  have hs : atomSpan ⟨7128,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7128,by decide⟩ = (⟨1103835857,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7128,by decide⟩ = (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7128_0_0j0
  · exact n7128_0_0j1
  · exact n7128_0_0j2
  · exact n7128_0_0j3
  · exact n7128_0_0j4
  · exact n7128_0_0j5
  · exact n7128_0_0j6
  · exact n7128_0_0j7
  · exact n7128_0_0j8
  · exact n7128_0_0j9
  · exact n7128_0_0j10
private theorem n7129_0_0j0 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t0
private theorem n7129_0_0j1 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t1
private theorem n7129_0_0j2 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t2
private theorem n7129_0_0j3 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t3
private theorem n7129_0_0j5 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t5
private theorem n7129_0_0j6 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7129_0_0v (fun _ => activeSpan131) n7129_0_0t6
private theorem n7129_0_0j7 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t7
private theorem n7129_0_0j8 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t8
private theorem n7129_0_0j9 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7129_0_0v (by simp) n7129_0_0t9
private theorem n7129_0_0j4 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7129_valid endpointValue7130_valid endpointPass7129_4
private theorem n7129_0_0j10 : SpanFeatureComponent (atomOwner ⟨7129,by decide⟩) 131 (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7129_valid endpointValue7130_valid endpointPass7129_10
theorem atomReplay7129 : Numerics.SpanFeatureBounds (atomOwner ⟨7129,by decide⟩) (atomSpan ⟨7129,by decide⟩) (atomLeft ⟨7129,by decide⟩) (atomRight ⟨7129,by decide⟩) := by
  have hs : atomSpan ⟨7129,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7129,by decide⟩ = (⟨3725500537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7129,by decide⟩ = (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7129_0_0j0
  · exact n7129_0_0j1
  · exact n7129_0_0j2
  · exact n7129_0_0j3
  · exact n7129_0_0j4
  · exact n7129_0_0j5
  · exact n7129_0_0j6
  · exact n7129_0_0j7
  · exact n7129_0_0j8
  · exact n7129_0_0j9
  · exact n7129_0_0j10
private theorem n7130_0_0j0 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t0
private theorem n7130_0_0j1 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t1
private theorem n7130_0_0j2 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t2
private theorem n7130_0_0j3 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t3
private theorem n7130_0_0j5 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t5
private theorem n7130_0_0j6 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7130_0_0v (fun _ => activeSpan131) n7130_0_0t6
private theorem n7130_0_0j7 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t7
private theorem n7130_0_0j8 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t8
private theorem n7130_0_0j9 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7130_0_0v (by simp) n7130_0_0t9
private theorem n7130_0_0j4 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7130_valid endpointValue7131_valid endpointPass7130_4
private theorem n7130_0_0j10 : SpanFeatureComponent (atomOwner ⟨7130,by decide⟩) 131 (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) (⟨269503,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7130_valid endpointValue7131_valid endpointPass7130_10
theorem atomReplay7130 : Numerics.SpanFeatureBounds (atomOwner ⟨7130,by decide⟩) (atomSpan ⟨7130,by decide⟩) (atomLeft ⟨7130,by decide⟩) (atomRight ⟨7130,by decide⟩) := by
  have hs : atomSpan ⟨7130,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7130,by decide⟩ = (⟨29804440177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7130,by decide⟩ = (⟨269503,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7130_0_0j0
  · exact n7130_0_0j1
  · exact n7130_0_0j2
  · exact n7130_0_0j3
  · exact n7130_0_0j4
  · exact n7130_0_0j5
  · exact n7130_0_0j6
  · exact n7130_0_0j7
  · exact n7130_0_0j8
  · exact n7130_0_0j9
  · exact n7130_0_0j10
private theorem n7131_0_0j0 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t0
private theorem n7131_0_0j1 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t1
private theorem n7131_0_0j2 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t2
private theorem n7131_0_0j3 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t3
private theorem n7131_0_0j5 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t5
private theorem n7131_0_0j6 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7131_0_0v (fun _ => activeSpan131) n7131_0_0t6
private theorem n7131_0_0j7 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t7
private theorem n7131_0_0j8 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t8
private theorem n7131_0_0j9 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7131_0_0v (by simp) n7131_0_0t9
private theorem n7131_0_0j4 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7131_valid endpointValue7132_valid endpointPass7131_4
private theorem n7131_0_0j10 : SpanFeatureComponent (atomOwner ⟨7131,by decide⟩) 131 (⟨269503,409600,by decide,by decide⟩ : ℚ) (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7131_valid endpointValue7132_valid endpointPass7131_10
theorem atomReplay7131 : Numerics.SpanFeatureBounds (atomOwner ⟨7131,by decide⟩) (atomSpan ⟨7131,by decide⟩) (atomLeft ⟨7131,by decide⟩) (atomRight ⟨7131,by decide⟩) := by
  have hs : atomSpan ⟨7131,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7131,by decide⟩ = (⟨269503,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7131,by decide⟩ = (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7131_0_0j0
  · exact n7131_0_0j1
  · exact n7131_0_0j2
  · exact n7131_0_0j3
  · exact n7131_0_0j4
  · exact n7131_0_0j5
  · exact n7131_0_0j6
  · exact n7131_0_0j7
  · exact n7131_0_0j8
  · exact n7131_0_0j9
  · exact n7131_0_0j10
private theorem n7132_0_0j0 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t0
private theorem n7132_0_0j1 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t1
private theorem n7132_0_0j2 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t2
private theorem n7132_0_0j3 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t3
private theorem n7132_0_0j5 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t5
private theorem n7132_0_0j6 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7132_0_0v (fun _ => activeSpan131) n7132_0_0t6
private theorem n7132_0_0j7 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t7
private theorem n7132_0_0j8 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t8
private theorem n7132_0_0j9 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7132_0_0v (by simp) n7132_0_0t9
private theorem n7132_0_0j4 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7132_valid endpointValue7133_valid endpointPass7132_4
private theorem n7132_0_0j10 : SpanFeatureComponent (atomOwner ⟨7132,by decide⟩) 131 (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7132_valid endpointValue7133_valid endpointPass7132_10
theorem atomReplay7132 : Numerics.SpanFeatureBounds (atomOwner ⟨7132,by decide⟩) (atomSpan ⟨7132,by decide⟩) (atomLeft ⟨7132,by decide⟩) (atomRight ⟨7132,by decide⟩) := by
  have hs : atomSpan ⟨7132,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7132,by decide⟩ = (⟨29805311087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7132,by decide⟩ = (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7132_0_0j0
  · exact n7132_0_0j1
  · exact n7132_0_0j2
  · exact n7132_0_0j3
  · exact n7132_0_0j4
  · exact n7132_0_0j5
  · exact n7132_0_0j6
  · exact n7132_0_0j7
  · exact n7132_0_0j8
  · exact n7132_0_0j9
  · exact n7132_0_0j10
private theorem n7133_0_0j0 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t0
private theorem n7133_0_0j1 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t1
private theorem n7133_0_0j2 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t2
private theorem n7133_0_0j3 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t3
private theorem n7133_0_0j5 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t5
private theorem n7133_0_0j6 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7133_0_0v (fun _ => activeSpan131) n7133_0_0t6
private theorem n7133_0_0j7 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t7
private theorem n7133_0_0j8 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t8
private theorem n7133_0_0j9 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7133_0_0v (by simp) n7133_0_0t9
private theorem n7133_0_0j4 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7133_valid endpointValue7134_valid endpointPass7133_4
private theorem n7133_0_0j10 : SpanFeatureComponent (atomOwner ⟨7133,by decide⟩) 131 (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7133_valid endpointValue7134_valid endpointPass7133_10
theorem atomReplay7133 : Numerics.SpanFeatureBounds (atomOwner ⟨7133,by decide⟩) (atomSpan ⟨7133,by decide⟩) (atomLeft ⟨7133,by decide⟩) (atomRight ⟨7133,by decide⟩) := by
  have hs : atomSpan ⟨7133,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7133,by decide⟩ = (⟨3725718263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7133,by decide⟩ = (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7133_0_0j0
  · exact n7133_0_0j1
  · exact n7133_0_0j2
  · exact n7133_0_0j3
  · exact n7133_0_0j4
  · exact n7133_0_0j5
  · exact n7133_0_0j6
  · exact n7133_0_0j7
  · exact n7133_0_0j8
  · exact n7133_0_0j9
  · exact n7133_0_0j10
private theorem n7134_0_0j0 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t0
private theorem n7134_0_0j1 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t1
private theorem n7134_0_0j2 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t2
private theorem n7134_0_0j3 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t3
private theorem n7134_0_0j5 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t5
private theorem n7134_0_0j6 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7134_0_0v (fun _ => activeSpan131) n7134_0_0t6
private theorem n7134_0_0j7 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t7
private theorem n7134_0_0j8 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t8
private theorem n7134_0_0j9 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7134_0_0v (by simp) n7134_0_0t9
private theorem n7134_0_0j4 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7134_valid endpointValue7135_valid endpointPass7134_4
private theorem n7134_0_0j10 : SpanFeatureComponent (atomOwner ⟨7134,by decide⟩) 131 (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) (⟨465728363,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7134_valid endpointValue7135_valid endpointPass7134_10
theorem atomReplay7134 : Numerics.SpanFeatureBounds (atomOwner ⟨7134,by decide⟩) (atomSpan ⟨7134,by decide⟩) (atomLeft ⟨7134,by decide⟩) (atomRight ⟨7134,by decide⟩) := by
  have hs : atomSpan ⟨7134,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7134,by decide⟩ = (⟨1103932623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7134,by decide⟩ = (⟨465728363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7134_0_0j0
  · exact n7134_0_0j1
  · exact n7134_0_0j2
  · exact n7134_0_0j3
  · exact n7134_0_0j4
  · exact n7134_0_0j5
  · exact n7134_0_0j6
  · exact n7134_0_0j7
  · exact n7134_0_0j8
  · exact n7134_0_0j9
  · exact n7134_0_0j10
private theorem n7135_0_0j0 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t0
private theorem n7135_0_0j1 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t1
private theorem n7135_0_0j2 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t2
private theorem n7135_0_0j3 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t3
private theorem n7135_0_0j5 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t5
private theorem n7135_0_0j6 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7135_0_0v (fun _ => activeSpan131) n7135_0_0t6
private theorem n7135_0_0j7 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t7
private theorem n7135_0_0j8 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t8
private theorem n7135_0_0j9 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7135_0_0v (by simp) n7135_0_0t9
private theorem n7135_0_0j4 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7135_valid endpointValue7136_valid endpointPass7135_4
private theorem n7135_0_0j10 : SpanFeatureComponent (atomOwner ⟨7135,by decide⟩) 131 (⟨465728363,707788800,by decide,by decide⟩ : ℚ) (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7135_valid endpointValue7136_valid endpointPass7135_10
theorem atomReplay7135 : Numerics.SpanFeatureBounds (atomOwner ⟨7135,by decide⟩) (atomSpan ⟨7135,by decide⟩) (atomLeft ⟨7135,by decide⟩) (atomRight ⟨7135,by decide⟩) := by
  have hs : atomSpan ⟨7135,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7135,by decide⟩ = (⟨465728363,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7135,by decide⟩ = (⟨29807049331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7135_0_0j0
  · exact n7135_0_0j1
  · exact n7135_0_0j2
  · exact n7135_0_0j3
  · exact n7135_0_0j4
  · exact n7135_0_0j5
  · exact n7135_0_0j6
  · exact n7135_0_0j7
  · exact n7135_0_0j8
  · exact n7135_0_0j9
  · exact n7135_0_0j10

theorem replayPart222 : CoversIndices AtomReplayed 7104 7136 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7104 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7104
  · intro h
    exact atomReplay7105
  · intro h
    exact atomReplay7106
  · intro h
    exact atomReplay7107
  · intro h
    exact atomReplay7108
  · intro h
    exact atomReplay7109
  · intro h
    exact atomReplay7110
  · intro h
    exact atomReplay7111
  · intro h
    exact atomReplay7112
  · intro h
    exact atomReplay7113
  · intro h
    exact atomReplay7114
  · intro h
    exact atomReplay7115
  · intro h
    exact atomReplay7116
  · intro h
    exact atomReplay7117
  · intro h
    exact atomReplay7118
  · intro h
    exact atomReplay7119
  · intro h
    exact atomReplay7120
  · intro h
    exact atomReplay7121
  · intro h
    exact atomReplay7122
  · intro h
    exact atomReplay7123
  · intro h
    exact atomReplay7124
  · intro h
    exact atomReplay7125
  · intro h
    exact atomReplay7126
  · intro h
    exact atomReplay7127
  · intro h
    exact atomReplay7128
  · intro h
    exact atomReplay7129
  · intro h
    exact atomReplay7130
  · intro h
    exact atomReplay7131
  · intro h
    exact atomReplay7132
  · intro h
    exact atomReplay7133
  · intro h
    exact atomReplay7134
  · intro h
    exact atomReplay7135
end Frankl.CertificateFeature
