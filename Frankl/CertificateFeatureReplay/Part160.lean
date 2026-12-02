import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part160
import Frankl.CertificateFeatureReplay.Part158
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5120_0_0j0 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t0
private theorem n5120_0_0j1 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t1
private theorem n5120_0_0j2 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t2
private theorem n5120_0_0j3 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t3
private theorem n5120_0_0j5 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t5
private theorem n5120_0_0j6 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5120_0_0v (fun _ => activeSpan128) n5120_0_0t6
private theorem n5120_0_0j7 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t7
private theorem n5120_0_0j8 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t8
private theorem n5120_0_0j9 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5120_0_0v (by simp) n5120_0_0t9
private theorem n5120_0_0j4 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5120_valid endpointValue5121_valid endpointPass5120_4
private theorem n5120_0_0j10 : SpanFeatureComponent (atomOwner ⟨5120,by decide⟩) 128 (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5120_valid endpointValue5121_valid endpointPass5120_10
theorem atomReplay5120 : Numerics.SpanFeatureBounds (atomOwner ⟨5120,by decide⟩) (atomSpan ⟨5120,by decide⟩) (atomLeft ⟨5120,by decide⟩) (atomRight ⟨5120,by decide⟩) := by
  have hs : atomSpan ⟨5120,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5120,by decide⟩ = (⟨29073225239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5120,by decide⟩ = (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5120_0_0j0
  · exact n5120_0_0j1
  · exact n5120_0_0j2
  · exact n5120_0_0j3
  · exact n5120_0_0j4
  · exact n5120_0_0j5
  · exact n5120_0_0j6
  · exact n5120_0_0j7
  · exact n5120_0_0j8
  · exact n5120_0_0j9
  · exact n5120_0_0j10
private theorem n5121_0_0j0 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t0
private theorem n5121_0_0j1 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t1
private theorem n5121_0_0j2 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t2
private theorem n5121_0_0j3 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t3
private theorem n5121_0_0j5 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t5
private theorem n5121_0_0j6 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5121_0_0v (fun _ => activeSpan128) n5121_0_0t6
private theorem n5121_0_0j7 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t7
private theorem n5121_0_0j8 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t8
private theorem n5121_0_0j9 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5121_0_0v (by simp) n5121_0_0t9
private theorem n5121_0_0j4 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5121_valid endpointValue5122_valid endpointPass5121_4
private theorem n5121_0_0j10 : SpanFeatureComponent (atomOwner ⟨5121,by decide⟩) 128 (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5121_valid endpointValue5122_valid endpointPass5121_10
theorem atomReplay5121 : Numerics.SpanFeatureBounds (atomOwner ⟨5121,by decide⟩) (atomSpan ⟨5121,by decide⟩) (atomLeft ⟨5121,by decide⟩) (atomRight ⟨5121,by decide⟩) := by
  have hs : atomSpan ⟨5121,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5121,by decide⟩ = (⟨3634206587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5121,by decide⟩ = (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5121_0_0j0
  · exact n5121_0_0j1
  · exact n5121_0_0j2
  · exact n5121_0_0j3
  · exact n5121_0_0j4
  · exact n5121_0_0j5
  · exact n5121_0_0j6
  · exact n5121_0_0j7
  · exact n5121_0_0j8
  · exact n5121_0_0j9
  · exact n5121_0_0j10
private theorem n5122_0_0j0 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t0
private theorem n5122_0_0j1 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t1
private theorem n5122_0_0j2 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t2
private theorem n5122_0_0j3 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t3
private theorem n5122_0_0j5 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t5
private theorem n5122_0_0j6 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5122_0_0v (fun _ => activeSpan128) n5122_0_0t6
private theorem n5122_0_0j7 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t7
private theorem n5122_0_0j8 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t8
private theorem n5122_0_0j9 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5122_0_0v (by simp) n5122_0_0t9
private theorem n5122_0_0j4 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5122_valid endpointValue5123_valid endpointPass5122_4
private theorem n5122_0_0j10 : SpanFeatureComponent (atomOwner ⟨5122,by decide⟩) 128 (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) (⟨454289201,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5122_valid endpointValue5123_valid endpointPass5122_10
theorem atomReplay5122 : Numerics.SpanFeatureBounds (atomOwner ⟨5122,by decide⟩) (atomSpan ⟨5122,by decide⟩) (atomLeft ⟨5122,by decide⟩) (atomRight ⟨5122,by decide⟩) := by
  have hs : atomSpan ⟨5122,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5122,by decide⟩ = (⟨1076817799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5122,by decide⟩ = (⟨454289201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5122_0_0j0
  · exact n5122_0_0j1
  · exact n5122_0_0j2
  · exact n5122_0_0j3
  · exact n5122_0_0j4
  · exact n5122_0_0j5
  · exact n5122_0_0j6
  · exact n5122_0_0j7
  · exact n5122_0_0j8
  · exact n5122_0_0j9
  · exact n5122_0_0j10
private theorem n5123_0_0j0 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t0
private theorem n5123_0_0j1 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t1
private theorem n5123_0_0j2 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t2
private theorem n5123_0_0j3 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t3
private theorem n5123_0_0j5 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t5
private theorem n5123_0_0j6 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5123_0_0v (fun _ => activeSpan128) n5123_0_0t6
private theorem n5123_0_0j7 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t7
private theorem n5123_0_0j8 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t8
private theorem n5123_0_0j9 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5123_0_0v (by simp) n5123_0_0t9
private theorem n5123_0_0j4 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5123_valid endpointValue5124_valid endpointPass5123_4
private theorem n5123_0_0j10 : SpanFeatureComponent (atomOwner ⟨5123,by decide⟩) 128 (⟨454289201,707788800,by decide,by decide⟩ : ℚ) (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5123_valid endpointValue5124_valid endpointPass5123_10
theorem atomReplay5123 : Numerics.SpanFeatureBounds (atomOwner ⟨5123,by decide⟩) (atomSpan ⟨5123,by decide⟩) (atomLeft ⟨5123,by decide⟩) (atomRight ⟨5123,by decide⟩) := by
  have hs : atomSpan ⟨5123,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5123,by decide⟩ = (⟨454289201,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5123,by decide⟩ = (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5123_0_0j0
  · exact n5123_0_0j1
  · exact n5123_0_0j2
  · exact n5123_0_0j3
  · exact n5123_0_0j4
  · exact n5123_0_0j5
  · exact n5123_0_0j6
  · exact n5123_0_0j7
  · exact n5123_0_0j8
  · exact n5123_0_0j9
  · exact n5123_0_0j10
private theorem n5124_0_0j0 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t0
private theorem n5124_0_0j1 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t1
private theorem n5124_0_0j2 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t2
private theorem n5124_0_0j3 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t3
private theorem n5124_0_0j5 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t5
private theorem n5124_0_0j6 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5124_0_0v (fun _ => activeSpan128) n5124_0_0t6
private theorem n5124_0_0j7 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t7
private theorem n5124_0_0j8 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t8
private theorem n5124_0_0j9 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5124_0_0v (by simp) n5124_0_0t9
private theorem n5124_0_0j4 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5124_valid endpointValue5125_valid endpointPass5124_4
private theorem n5124_0_0j10 : SpanFeatureComponent (atomOwner ⟨5124,by decide⟩) 128 (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) (⟨134608179,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5124_valid endpointValue5125_valid endpointPass5124_10
theorem atomReplay5124 : Numerics.SpanFeatureBounds (atomOwner ⟨5124,by decide⟩) (atomSpan ⟨5124,by decide⟩) (atomLeft ⟨5124,by decide⟩) (atomRight ⟨5124,by decide⟩) := by
  have hs : atomSpan ⟨5124,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5124,by decide⟩ = (⟨29074937563,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5124,by decide⟩ = (⟨134608179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5124_0_0j0
  · exact n5124_0_0j1
  · exact n5124_0_0j2
  · exact n5124_0_0j3
  · exact n5124_0_0j4
  · exact n5124_0_0j5
  · exact n5124_0_0j6
  · exact n5124_0_0j7
  · exact n5124_0_0j8
  · exact n5124_0_0j9
  · exact n5124_0_0j10
private theorem n5125_0_0j0 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t0
private theorem n5125_0_0j1 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t1
private theorem n5125_0_0j2 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t2
private theorem n5125_0_0j3 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t3
private theorem n5125_0_0j5 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t5
private theorem n5125_0_0j6 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5125_0_0v (fun _ => activeSpan128) n5125_0_0t6
private theorem n5125_0_0j7 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t7
private theorem n5125_0_0j8 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t8
private theorem n5125_0_0j9 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5125_0_0v (by simp) n5125_0_0t9
private theorem n5125_0_0j4 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5125_valid endpointValue5126_valid endpointPass5125_4
private theorem n5125_0_0j10 : SpanFeatureComponent (atomOwner ⟨5125,by decide⟩) 128 (⟨134608179,209715200,by decide,by decide⟩ : ℚ) (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5125_valid endpointValue5126_valid endpointPass5125_10
theorem atomReplay5125 : Numerics.SpanFeatureBounds (atomOwner ⟨5125,by decide⟩) (atomSpan ⟨5125,by decide⟩) (atomLeft ⟨5125,by decide⟩) (atomRight ⟨5125,by decide⟩) := by
  have hs : atomSpan ⟨5125,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5125,by decide⟩ = (⟨134608179,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5125,by decide⟩ = (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5125_0_0j0
  · exact n5125_0_0j1
  · exact n5125_0_0j2
  · exact n5125_0_0j3
  · exact n5125_0_0j4
  · exact n5125_0_0j5
  · exact n5125_0_0j6
  · exact n5125_0_0j7
  · exact n5125_0_0j8
  · exact n5125_0_0j9
  · exact n5125_0_0j10
private theorem n5126_0_0j0 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t0
private theorem n5126_0_0j1 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t1
private theorem n5126_0_0j2 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t2
private theorem n5126_0_0j3 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t3
private theorem n5126_0_0j5 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t5
private theorem n5126_0_0j6 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5126_0_0v (fun _ => activeSpan128) n5126_0_0t6
private theorem n5126_0_0j7 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t7
private theorem n5126_0_0j8 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t8
private theorem n5126_0_0j9 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5126_0_0v (by simp) n5126_0_0t9
private theorem n5126_0_0j4 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5126_valid endpointValue5127_valid endpointPass5126_4
private theorem n5126_0_0j10 : SpanFeatureComponent (atomOwner ⟨5126,by decide⟩) 128 (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) (⟨110917,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5126_valid endpointValue5127_valid endpointPass5126_10
theorem atomReplay5126 : Numerics.SpanFeatureBounds (atomOwner ⟨5126,by decide⟩) (atomSpan ⟨5126,by decide⟩) (atomLeft ⟨5126,by decide⟩) (atomRight ⟨5126,by decide⟩) := by
  have hs : atomSpan ⟨5126,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5126,by decide⟩ = (⟨29075796161,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5126,by decide⟩ = (⟨110917,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5126_0_0j0
  · exact n5126_0_0j1
  · exact n5126_0_0j2
  · exact n5126_0_0j3
  · exact n5126_0_0j4
  · exact n5126_0_0j5
  · exact n5126_0_0j6
  · exact n5126_0_0j7
  · exact n5126_0_0j8
  · exact n5126_0_0j9
  · exact n5126_0_0j10
private theorem n5127_0_0j0 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t0
private theorem n5127_0_0j1 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t1
private theorem n5127_0_0j2 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t2
private theorem n5127_0_0j3 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t3
private theorem n5127_0_0j5 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t5
private theorem n5127_0_0j6 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5127_0_0v (fun _ => activeSpan128) n5127_0_0t6
private theorem n5127_0_0j7 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t7
private theorem n5127_0_0j8 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t8
private theorem n5127_0_0j9 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5127_0_0v (by simp) n5127_0_0t9
private theorem n5127_0_0j4 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5127_valid endpointValue5128_valid endpointPass5127_4
private theorem n5127_0_0j10 : SpanFeatureComponent (atomOwner ⟨5127,by decide⟩) 128 (⟨110917,172800,by decide,by decide⟩ : ℚ) (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5127_valid endpointValue5128_valid endpointPass5127_10
theorem atomReplay5127 : Numerics.SpanFeatureBounds (atomOwner ⟨5127,by decide⟩) (atomSpan ⟨5127,by decide⟩) (atomLeft ⟨5127,by decide⟩) (atomRight ⟨5127,by decide⟩) := by
  have hs : atomSpan ⟨5127,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5127,by decide⟩ = (⟨110917,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5127,by decide⟩ = (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5127_0_0j0
  · exact n5127_0_0j1
  · exact n5127_0_0j2
  · exact n5127_0_0j3
  · exact n5127_0_0j4
  · exact n5127_0_0j5
  · exact n5127_0_0j6
  · exact n5127_0_0j7
  · exact n5127_0_0j8
  · exact n5127_0_0j9
  · exact n5127_0_0j10
private theorem n5128_0_0j0 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t0
private theorem n5128_0_0j1 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t1
private theorem n5128_0_0j2 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t2
private theorem n5128_0_0j3 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t3
private theorem n5128_0_0j5 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t5
private theorem n5128_0_0j6 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5128_0_0v (fun _ => activeSpan128) n5128_0_0t6
private theorem n5128_0_0j7 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t7
private theorem n5128_0_0j8 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t8
private theorem n5128_0_0j9 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5128_0_0v (by simp) n5128_0_0t9
private theorem n5128_0_0j4 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5128_valid endpointValue5129_valid endpointPass5128_4
private theorem n5128_0_0j10 : SpanFeatureComponent (atomOwner ⟨5128,by decide⟩) 128 (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5128_valid endpointValue5129_valid endpointPass5128_10
theorem atomReplay5128 : Numerics.SpanFeatureBounds (atomOwner ⟨5128,by decide⟩) (atomSpan ⟨5128,by decide⟩) (atomLeft ⟨5128,by decide⟩) (atomRight ⟨5128,by decide⟩) := by
  have hs : atomSpan ⟨5128,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5128,by decide⟩ = (⟨1076913197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5128,by decide⟩ = (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5128_0_0j0
  · exact n5128_0_0j1
  · exact n5128_0_0j2
  · exact n5128_0_0j3
  · exact n5128_0_0j4
  · exact n5128_0_0j5
  · exact n5128_0_0j6
  · exact n5128_0_0j7
  · exact n5128_0_0j8
  · exact n5128_0_0j9
  · exact n5128_0_0j10
private theorem n5129_0_0j0 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t0
private theorem n5129_0_0j1 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t1
private theorem n5129_0_0j2 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t2
private theorem n5129_0_0j3 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t3
private theorem n5129_0_0j5 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t5
private theorem n5129_0_0j6 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5129_0_0v (fun _ => activeSpan128) n5129_0_0t6
private theorem n5129_0_0j7 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t7
private theorem n5129_0_0j8 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t8
private theorem n5129_0_0j9 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5129_0_0v (by simp) n5129_0_0t9
private theorem n5129_0_0j4 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5129_valid endpointValue5130_valid endpointPass5129_4
private theorem n5129_0_0j10 : SpanFeatureComponent (atomOwner ⟨5129,by decide⟩) 128 (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5129_valid endpointValue5130_valid endpointPass5129_10
theorem atomReplay5129 : Numerics.SpanFeatureBounds (atomOwner ⟨5129,by decide⟩) (atomSpan ⟨5129,by decide⟩) (atomLeft ⟨5129,by decide⟩) (atomRight ⟨5129,by decide⟩) := by
  have hs : atomSpan ⟨5129,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5129,by decide⟩ = (⟨3634635871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5129,by decide⟩ = (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5129_0_0j0
  · exact n5129_0_0j1
  · exact n5129_0_0j2
  · exact n5129_0_0j3
  · exact n5129_0_0j4
  · exact n5129_0_0j5
  · exact n5129_0_0j6
  · exact n5129_0_0j7
  · exact n5129_0_0j8
  · exact n5129_0_0j9
  · exact n5129_0_0j10
private theorem n5130_0_0j0 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t0
private theorem n5130_0_0j1 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t1
private theorem n5130_0_0j2 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t2
private theorem n5130_0_0j3 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t3
private theorem n5130_0_0j5 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t5
private theorem n5130_0_0j6 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5130_0_0v (fun _ => activeSpan128) n5130_0_0t6
private theorem n5130_0_0j7 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t7
private theorem n5130_0_0j8 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t8
private theorem n5130_0_0j9 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5130_0_0v (by simp) n5130_0_0t9
private theorem n5130_0_0j4 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5130_valid endpointValue5131_valid endpointPass5130_4
private theorem n5130_0_0j10 : SpanFeatureComponent (atomOwner ⟨5130,by decide⟩) 128 (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) (⟨16827517,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5130_valid endpointValue5131_valid endpointPass5130_10
theorem atomReplay5130 : Numerics.SpanFeatureBounds (atomOwner ⟨5130,by decide⟩) (atomSpan ⟨5130,by decide⟩) (atomLeft ⟨5130,by decide⟩) (atomRight ⟨5130,by decide⟩) := by
  have hs : atomSpan ⟨5130,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5130,by decide⟩ = (⟨29077517989,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5130,by decide⟩ = (⟨16827517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5130_0_0j0
  · exact n5130_0_0j1
  · exact n5130_0_0j2
  · exact n5130_0_0j3
  · exact n5130_0_0j4
  · exact n5130_0_0j5
  · exact n5130_0_0j6
  · exact n5130_0_0j7
  · exact n5130_0_0j8
  · exact n5130_0_0j9
  · exact n5130_0_0j10
private theorem n5131_0_0j0 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t0
private theorem n5131_0_0j1 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t1
private theorem n5131_0_0j2 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t2
private theorem n5131_0_0j3 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t3
private theorem n5131_0_0j5 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t5
private theorem n5131_0_0j6 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5131_0_0v (fun _ => activeSpan128) n5131_0_0t6
private theorem n5131_0_0j7 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t7
private theorem n5131_0_0j8 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t8
private theorem n5131_0_0j9 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5131_0_0v (by simp) n5131_0_0t9
private theorem n5131_0_0j4 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5131_valid endpointValue5132_valid endpointPass5131_4
private theorem n5131_0_0j10 : SpanFeatureComponent (atomOwner ⟨5131,by decide⟩) 128 (⟨16827517,26214400,by decide,by decide⟩ : ℚ) (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5131_valid endpointValue5132_valid endpointPass5131_10
theorem atomReplay5131 : Numerics.SpanFeatureBounds (atomOwner ⟨5131,by decide⟩) (atomSpan ⟨5131,by decide⟩) (atomLeft ⟨5131,by decide⟩) (atomRight ⟨5131,by decide⟩) := by
  have hs : atomSpan ⟨5131,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5131,by decide⟩ = (⟨16827517,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5131,by decide⟩ = (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5131_0_0j0
  · exact n5131_0_0j1
  · exact n5131_0_0j2
  · exact n5131_0_0j3
  · exact n5131_0_0j4
  · exact n5131_0_0j5
  · exact n5131_0_0j6
  · exact n5131_0_0j7
  · exact n5131_0_0j8
  · exact n5131_0_0j9
  · exact n5131_0_0j10
private theorem n5132_0_0j0 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t0
private theorem n5132_0_0j1 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t1
private theorem n5132_0_0j2 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t2
private theorem n5132_0_0j3 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t3
private theorem n5132_0_0j5 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t5
private theorem n5132_0_0j6 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5132_0_0v (fun _ => activeSpan128) n5132_0_0t6
private theorem n5132_0_0j7 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t7
private theorem n5132_0_0j8 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t8
private theorem n5132_0_0j9 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5132_0_0v (by simp) n5132_0_0t9
private theorem n5132_0_0j4 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5132_valid endpointValue5133_valid endpointPass5132_4
private theorem n5132_0_0j10 : SpanFeatureComponent (atomOwner ⟨5132,by decide⟩) 128 (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5132_valid endpointValue5133_valid endpointPass5132_10
theorem atomReplay5132 : Numerics.SpanFeatureBounds (atomOwner ⟨5132,by decide⟩) (atomSpan ⟨5132,by decide⟩) (atomLeft ⟨5132,by decide⟩) (atomRight ⟨5132,by decide⟩) := by
  have hs : atomSpan ⟨5132,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5132,by decide⟩ = (⟨29078381123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5132,by decide⟩ = (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5132_0_0j0
  · exact n5132_0_0j1
  · exact n5132_0_0j2
  · exact n5132_0_0j3
  · exact n5132_0_0j4
  · exact n5132_0_0j5
  · exact n5132_0_0j6
  · exact n5132_0_0j7
  · exact n5132_0_0j8
  · exact n5132_0_0j9
  · exact n5132_0_0j10
private theorem n5133_0_0j0 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t0
private theorem n5133_0_0j1 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t1
private theorem n5133_0_0j2 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t2
private theorem n5133_0_0j3 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t3
private theorem n5133_0_0j5 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t5
private theorem n5133_0_0j6 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5133_0_0v (fun _ => activeSpan128) n5133_0_0t6
private theorem n5133_0_0j7 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t7
private theorem n5133_0_0j8 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t8
private theorem n5133_0_0j9 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5133_0_0v (by simp) n5133_0_0t9
private theorem n5133_0_0j4 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5133_valid endpointValue5134_valid endpointPass5133_4
private theorem n5133_0_0j10 : SpanFeatureComponent (atomOwner ⟨5133,by decide⟩) 128 (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5133_valid endpointValue5134_valid endpointPass5133_10
theorem atomReplay5133 : Numerics.SpanFeatureBounds (atomOwner ⟨5133,by decide⟩) (atomSpan ⟨5133,by decide⟩) (atomLeft ⟨5133,by decide⟩) (atomRight ⟨5133,by decide⟩) := by
  have hs : atomSpan ⟨5133,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5133,by decide⟩ = (⟨3634851653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5133,by decide⟩ = (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5133_0_0j0
  · exact n5133_0_0j1
  · exact n5133_0_0j2
  · exact n5133_0_0j3
  · exact n5133_0_0j4
  · exact n5133_0_0j5
  · exact n5133_0_0j6
  · exact n5133_0_0j7
  · exact n5133_0_0j8
  · exact n5133_0_0j9
  · exact n5133_0_0j10
private theorem n5134_0_0j0 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t0
private theorem n5134_0_0j1 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t1
private theorem n5134_0_0j2 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t2
private theorem n5134_0_0j3 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t3
private theorem n5134_0_0j5 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t5
private theorem n5134_0_0j6 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5134_0_0v (fun _ => activeSpan128) n5134_0_0t6
private theorem n5134_0_0j7 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t7
private theorem n5134_0_0j8 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t8
private theorem n5134_0_0j9 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5134_0_0v (by simp) n5134_0_0t9
private theorem n5134_0_0j4 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5134_valid endpointValue5135_valid endpointPass5134_4
private theorem n5134_0_0j10 : SpanFeatureComponent (atomOwner ⟨5134,by decide⟩) 128 (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) (⟨56796247,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5134_valid endpointValue5135_valid endpointPass5134_10
theorem atomReplay5134 : Numerics.SpanFeatureBounds (atomOwner ⟨5134,by decide⟩) (atomSpan ⟨5134,by decide⟩) (atomLeft ⟨5134,by decide⟩) (atomRight ⟨5134,by decide⟩) := by
  have hs : atomSpan ⟨5134,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5134,by decide⟩ = (⟨1077009099,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5134,by decide⟩ = (⟨56796247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5134_0_0j0
  · exact n5134_0_0j1
  · exact n5134_0_0j2
  · exact n5134_0_0j3
  · exact n5134_0_0j4
  · exact n5134_0_0j5
  · exact n5134_0_0j6
  · exact n5134_0_0j7
  · exact n5134_0_0j8
  · exact n5134_0_0j9
  · exact n5134_0_0j10
private theorem n5135_0_0j0 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t0
private theorem n5135_0_0j1 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t1
private theorem n5135_0_0j2 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t2
private theorem n5135_0_0j3 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t3
private theorem n5135_0_0j5 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t5
private theorem n5135_0_0j6 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5135_0_0v (fun _ => activeSpan128) n5135_0_0t6
private theorem n5135_0_0j7 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t7
private theorem n5135_0_0j8 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t8
private theorem n5135_0_0j9 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5135_0_0v (by simp) n5135_0_0t9
private theorem n5135_0_0j4 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5135_valid endpointValue5136_valid endpointPass5135_4
private theorem n5135_0_0j10 : SpanFeatureComponent (atomOwner ⟨5135,by decide⟩) 128 (⟨56796247,88473600,by decide,by decide⟩ : ℚ) (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5135_valid endpointValue5136_valid endpointPass5135_10
theorem atomReplay5135 : Numerics.SpanFeatureBounds (atomOwner ⟨5135,by decide⟩) (atomSpan ⟨5135,by decide⟩) (atomLeft ⟨5135,by decide⟩) (atomRight ⟨5135,by decide⟩) := by
  have hs : atomSpan ⟨5135,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5135,by decide⟩ = (⟨56796247,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5135,by decide⟩ = (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5135_0_0j0
  · exact n5135_0_0j1
  · exact n5135_0_0j2
  · exact n5135_0_0j3
  · exact n5135_0_0j4
  · exact n5135_0_0j5
  · exact n5135_0_0j6
  · exact n5135_0_0j7
  · exact n5135_0_0j8
  · exact n5135_0_0j9
  · exact n5135_0_0j10
private theorem n5136_0_0j0 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t0
private theorem n5136_0_0j1 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t1
private theorem n5136_0_0j2 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t2
private theorem n5136_0_0j3 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t3
private theorem n5136_0_0j5 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t5
private theorem n5136_0_0j6 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5136_0_0v (fun _ => activeSpan128) n5136_0_0t6
private theorem n5136_0_0j7 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t7
private theorem n5136_0_0j8 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t8
private theorem n5136_0_0j9 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5136_0_0v (by simp) n5136_0_0t9
private theorem n5136_0_0j4 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5136_valid endpointValue5137_valid endpointPass5136_4
private theorem n5136_0_0j10 : SpanFeatureComponent (atomOwner ⟨5136,by decide⟩) 128 (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) (⟨134632153,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5136_valid endpointValue5137_valid endpointPass5136_10
theorem atomReplay5136 : Numerics.SpanFeatureBounds (atomOwner ⟨5136,by decide⟩) (atomSpan ⟨5136,by decide⟩) (atomLeft ⟨5136,by decide⟩) (atomRight ⟨5136,by decide⟩) := by
  have hs : atomSpan ⟨5136,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5136,by decide⟩ = (⟨29080111591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5136,by decide⟩ = (⟨134632153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5136_0_0j0
  · exact n5136_0_0j1
  · exact n5136_0_0j2
  · exact n5136_0_0j3
  · exact n5136_0_0j4
  · exact n5136_0_0j5
  · exact n5136_0_0j6
  · exact n5136_0_0j7
  · exact n5136_0_0j8
  · exact n5136_0_0j9
  · exact n5136_0_0j10
private theorem n5137_0_0j0 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t0
private theorem n5137_0_0j1 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t1
private theorem n5137_0_0j2 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t2
private theorem n5137_0_0j3 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t3
private theorem n5137_0_0j5 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t5
private theorem n5137_0_0j6 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5137_0_0v (fun _ => activeSpan128) n5137_0_0t6
private theorem n5137_0_0j7 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t7
private theorem n5137_0_0j8 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t8
private theorem n5137_0_0j9 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5137_0_0v (by simp) n5137_0_0t9
private theorem n5137_0_0j4 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5137_valid endpointValue5138_valid endpointPass5137_4
private theorem n5137_0_0j10 : SpanFeatureComponent (atomOwner ⟨5137,by decide⟩) 128 (⟨134632153,209715200,by decide,by decide⟩ : ℚ) (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5137_valid endpointValue5138_valid endpointPass5137_10
theorem atomReplay5137 : Numerics.SpanFeatureBounds (atomOwner ⟨5137,by decide⟩) (atomSpan ⟨5137,by decide⟩) (atomLeft ⟨5137,by decide⟩) (atomRight ⟨5137,by decide⟩) := by
  have hs : atomSpan ⟨5137,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5137,by decide⟩ = (⟨134632153,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5137,by decide⟩ = (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5137_0_0j0
  · exact n5137_0_0j1
  · exact n5137_0_0j2
  · exact n5137_0_0j3
  · exact n5137_0_0j4
  · exact n5137_0_0j5
  · exact n5137_0_0j6
  · exact n5137_0_0j7
  · exact n5137_0_0j8
  · exact n5137_0_0j9
  · exact n5137_0_0j10
private theorem n5138_0_0j0 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t0
private theorem n5138_0_0j1 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t1
private theorem n5138_0_0j2 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t2
private theorem n5138_0_0j3 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t3
private theorem n5138_0_0j5 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t5
private theorem n5138_0_0j6 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5138_0_0v (fun _ => activeSpan128) n5138_0_0t6
private theorem n5138_0_0j7 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t7
private theorem n5138_0_0j8 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t8
private theorem n5138_0_0j9 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5138_0_0v (by simp) n5138_0_0t9
private theorem n5138_0_0j4 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5138_valid endpointValue5139_valid endpointPass5138_4
private theorem n5138_0_0j10 : SpanFeatureComponent (atomOwner ⟨5138,by decide⟩) 128 (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) (⟨454397077,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5138_valid endpointValue5139_valid endpointPass5138_10
theorem atomReplay5138 : Numerics.SpanFeatureBounds (atomOwner ⟨5138,by decide⟩) (atomSpan ⟨5138,by decide⟩) (atomLeft ⟨5138,by decide⟩) (atomRight ⟨5138,by decide⟩) := by
  have hs : atomSpan ⟨5138,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5138,by decide⟩ = (⟨29080978829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5138,by decide⟩ = (⟨454397077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5138_0_0j0
  · exact n5138_0_0j1
  · exact n5138_0_0j2
  · exact n5138_0_0j3
  · exact n5138_0_0j4
  · exact n5138_0_0j5
  · exact n5138_0_0j6
  · exact n5138_0_0j7
  · exact n5138_0_0j8
  · exact n5138_0_0j9
  · exact n5138_0_0j10
private theorem n5139_0_0j0 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t0
private theorem n5139_0_0j1 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t1
private theorem n5139_0_0j2 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t2
private theorem n5139_0_0j3 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t3
private theorem n5139_0_0j5 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t5
private theorem n5139_0_0j6 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5139_0_0v (fun _ => activeSpan128) n5139_0_0t6
private theorem n5139_0_0j7 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t7
private theorem n5139_0_0j8 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t8
private theorem n5139_0_0j9 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5139_0_0v (by simp) n5139_0_0t9
private theorem n5139_0_0j4 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5139_valid endpointValue5140_valid endpointPass5139_4
private theorem n5139_0_0j10 : SpanFeatureComponent (atomOwner ⟨5139,by decide⟩) 128 (⟨454397077,707788800,by decide,by decide⟩ : ℚ) (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5139_valid endpointValue5140_valid endpointPass5139_10
theorem atomReplay5139 : Numerics.SpanFeatureBounds (atomOwner ⟨5139,by decide⟩) (atomSpan ⟨5139,by decide⟩) (atomLeft ⟨5139,by decide⟩) (atomRight ⟨5139,by decide⟩) := by
  have hs : atomSpan ⟨5139,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5139,by decide⟩ = (⟨454397077,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5139,by decide⟩ = (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5139_0_0j0
  · exact n5139_0_0j1
  · exact n5139_0_0j2
  · exact n5139_0_0j3
  · exact n5139_0_0j4
  · exact n5139_0_0j5
  · exact n5139_0_0j6
  · exact n5139_0_0j7
  · exact n5139_0_0j8
  · exact n5139_0_0j9
  · exact n5139_0_0j10
private theorem n5140_0_0j0 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t0
private theorem n5140_0_0j1 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t1
private theorem n5140_0_0j2 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t2
private theorem n5140_0_0j3 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t3
private theorem n5140_0_0j5 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t5
private theorem n5140_0_0j6 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5140_0_0v (fun _ => activeSpan128) n5140_0_0t6
private theorem n5140_0_0j7 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t7
private theorem n5140_0_0j8 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t8
private theorem n5140_0_0j9 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5140_0_0v (by simp) n5140_0_0t9
private theorem n5140_0_0j4 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5140_valid endpointValue5141_valid endpointPass5140_4
private theorem n5140_0_0j10 : SpanFeatureComponent (atomOwner ⟨5140,by decide⟩) 128 (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5140_valid endpointValue5141_valid endpointPass5140_10
theorem atomReplay5140 : Numerics.SpanFeatureBounds (atomOwner ⟨5140,by decide⟩) (atomSpan ⟨5140,by decide⟩) (atomLeft ⟨5140,by decide⟩) (atomRight ⟨5140,by decide⟩) := by
  have hs : atomSpan ⟨5140,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5140,by decide⟩ = (⟨1077105457,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5140,by decide⟩ = (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5140_0_0j0
  · exact n5140_0_0j1
  · exact n5140_0_0j2
  · exact n5140_0_0j3
  · exact n5140_0_0j4
  · exact n5140_0_0j5
  · exact n5140_0_0j6
  · exact n5140_0_0j7
  · exact n5140_0_0j8
  · exact n5140_0_0j9
  · exact n5140_0_0j10
private theorem n5141_0_0j0 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t0
private theorem n5141_0_0j1 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t1
private theorem n5141_0_0j2 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t2
private theorem n5141_0_0j3 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t3
private theorem n5141_0_0j5 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t5
private theorem n5141_0_0j6 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5141_0_0v (fun _ => activeSpan128) n5141_0_0t6
private theorem n5141_0_0j7 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t7
private theorem n5141_0_0j8 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t8
private theorem n5141_0_0j9 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5141_0_0v (by simp) n5141_0_0t9
private theorem n5141_0_0j4 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5141_valid endpointValue5142_valid endpointPass5141_4
private theorem n5141_0_0j10 : SpanFeatureComponent (atomOwner ⟨5141,by decide⟩) 128 (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5141_valid endpointValue5142_valid endpointPass5141_10
theorem atomReplay5141 : Numerics.SpanFeatureBounds (atomOwner ⟨5141,by decide⟩) (atomSpan ⟨5141,by decide⟩) (atomLeft ⟨5141,by decide⟩) (atomRight ⟨5141,by decide⟩) := by
  have hs : atomSpan ⟨5141,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5141,by decide⟩ = (⟨3635285257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5141,by decide⟩ = (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5141_0_0j0
  · exact n5141_0_0j1
  · exact n5141_0_0j2
  · exact n5141_0_0j3
  · exact n5141_0_0j4
  · exact n5141_0_0j5
  · exact n5141_0_0j6
  · exact n5141_0_0j7
  · exact n5141_0_0j8
  · exact n5141_0_0j9
  · exact n5141_0_0j10
private theorem n5142_0_0j0 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t0
private theorem n5142_0_0j1 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t1
private theorem n5142_0_0j2 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t2
private theorem n5142_0_0j3 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t3
private theorem n5142_0_0j5 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t5
private theorem n5142_0_0j6 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5142_0_0v (fun _ => activeSpan128) n5142_0_0t6
private theorem n5142_0_0j7 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t7
private theorem n5142_0_0j8 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t8
private theorem n5142_0_0j9 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5142_0_0v (by simp) n5142_0_0t9
private theorem n5142_0_0j4 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5142_valid endpointValue5143_valid endpointPass5142_4
private theorem n5142_0_0j10 : SpanFeatureComponent (atomOwner ⟨5142,by decide⟩) 128 (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) (⟨262977,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5142_valid endpointValue5143_valid endpointPass5142_10
theorem atomReplay5142 : Numerics.SpanFeatureBounds (atomOwner ⟨5142,by decide⟩) (atomSpan ⟨5142,by decide⟩) (atomLeft ⟨5142,by decide⟩) (atomRight ⟨5142,by decide⟩) := by
  have hs : atomSpan ⟨5142,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5142,by decide⟩ = (⟨29082717073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5142,by decide⟩ = (⟨262977,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5142_0_0j0
  · exact n5142_0_0j1
  · exact n5142_0_0j2
  · exact n5142_0_0j3
  · exact n5142_0_0j4
  · exact n5142_0_0j5
  · exact n5142_0_0j6
  · exact n5142_0_0j7
  · exact n5142_0_0j8
  · exact n5142_0_0j9
  · exact n5142_0_0j10
private theorem n5143_0_0j0 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t0
private theorem n5143_0_0j1 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t1
private theorem n5143_0_0j2 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t2
private theorem n5143_0_0j3 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t3
private theorem n5143_0_0j5 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t5
private theorem n5143_0_0j6 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5143_0_0v (fun _ => activeSpan128) n5143_0_0t6
private theorem n5143_0_0j7 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t7
private theorem n5143_0_0j8 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t8
private theorem n5143_0_0j9 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5143_0_0v (by simp) n5143_0_0t9
private theorem n5143_0_0j4 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5143_valid endpointValue5144_valid endpointPass5143_4
private theorem n5143_0_0j10 : SpanFeatureComponent (atomOwner ⟨5143,by decide⟩) 128 (⟨262977,409600,by decide,by decide⟩ : ℚ) (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5143_valid endpointValue5144_valid endpointPass5143_10
theorem atomReplay5143 : Numerics.SpanFeatureBounds (atomOwner ⟨5143,by decide⟩) (atomSpan ⟨5143,by decide⟩) (atomLeft ⟨5143,by decide⟩) (atomRight ⟨5143,by decide⟩) := by
  have hs : atomSpan ⟨5143,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5143,by decide⟩ = (⟨262977,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5143,by decide⟩ = (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5143_0_0j0
  · exact n5143_0_0j1
  · exact n5143_0_0j2
  · exact n5143_0_0j3
  · exact n5143_0_0j4
  · exact n5143_0_0j5
  · exact n5143_0_0j6
  · exact n5143_0_0j7
  · exact n5143_0_0j8
  · exact n5143_0_0j9
  · exact n5143_0_0j10
private theorem n5144_0_0j0 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t0
private theorem n5144_0_0j1 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t1
private theorem n5144_0_0j2 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t2
private theorem n5144_0_0j3 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t3
private theorem n5144_0_0j5 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t5
private theorem n5144_0_0j6 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5144_0_0v (fun _ => activeSpan128) n5144_0_0t6
private theorem n5144_0_0j7 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t7
private theorem n5144_0_0j8 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t8
private theorem n5144_0_0j9 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5144_0_0v (by simp) n5144_0_0t9
private theorem n5144_0_0j4 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5144_valid endpointValue5145_valid endpointPass5144_4
private theorem n5144_0_0j10 : SpanFeatureComponent (atomOwner ⟨5144,by decide⟩) 128 (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5144_valid endpointValue5145_valid endpointPass5144_10
theorem atomReplay5144 : Numerics.SpanFeatureBounds (atomOwner ⟨5144,by decide⟩) (atomSpan ⟨5144,by decide⟩) (atomLeft ⟨5144,by decide⟩) (atomRight ⟨5144,by decide⟩) := by
  have hs : atomSpan ⟨5144,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5144,by decide⟩ = (⟨29083587983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5144,by decide⟩ = (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5144_0_0j0
  · exact n5144_0_0j1
  · exact n5144_0_0j2
  · exact n5144_0_0j3
  · exact n5144_0_0j4
  · exact n5144_0_0j5
  · exact n5144_0_0j6
  · exact n5144_0_0j7
  · exact n5144_0_0j8
  · exact n5144_0_0j9
  · exact n5144_0_0j10
private theorem n5145_0_0j0 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t0
private theorem n5145_0_0j1 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t1
private theorem n5145_0_0j2 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t2
private theorem n5145_0_0j3 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t3
private theorem n5145_0_0j5 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t5
private theorem n5145_0_0j6 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5145_0_0v (fun _ => activeSpan128) n5145_0_0t6
private theorem n5145_0_0j7 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t7
private theorem n5145_0_0j8 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t8
private theorem n5145_0_0j9 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5145_0_0v (by simp) n5145_0_0t9
private theorem n5145_0_0j4 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5145_valid endpointValue5146_valid endpointPass5145_4
private theorem n5145_0_0j10 : SpanFeatureComponent (atomOwner ⟨5145,by decide⟩) 128 (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5145_valid endpointValue5146_valid endpointPass5145_10
theorem atomReplay5145 : Numerics.SpanFeatureBounds (atomOwner ⟨5145,by decide⟩) (atomSpan ⟨5145,by decide⟩) (atomLeft ⟨5145,by decide⟩) (atomRight ⟨5145,by decide⟩) := by
  have hs : atomSpan ⟨5145,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5145,by decide⟩ = (⟨3635502983,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5145,by decide⟩ = (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5145_0_0j0
  · exact n5145_0_0j1
  · exact n5145_0_0j2
  · exact n5145_0_0j3
  · exact n5145_0_0j4
  · exact n5145_0_0j5
  · exact n5145_0_0j6
  · exact n5145_0_0j7
  · exact n5145_0_0j8
  · exact n5145_0_0j9
  · exact n5145_0_0j10
private theorem n5146_0_0j0 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t0
private theorem n5146_0_0j1 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t1
private theorem n5146_0_0j2 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t2
private theorem n5146_0_0j3 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t3
private theorem n5146_0_0j5 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t5
private theorem n5146_0_0j6 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5146_0_0v (fun _ => activeSpan128) n5146_0_0t6
private theorem n5146_0_0j7 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t7
private theorem n5146_0_0j8 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t8
private theorem n5146_0_0j9 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5146_0_0v (by simp) n5146_0_0t9
private theorem n5146_0_0j4 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5146_valid endpointValue5147_valid endpointPass5146_4
private theorem n5146_0_0j10 : SpanFeatureComponent (atomOwner ⟨5146,by decide⟩) 128 (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) (⟨454451507,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5146_valid endpointValue5147_valid endpointPass5146_10
theorem atomReplay5146 : Numerics.SpanFeatureBounds (atomOwner ⟨5146,by decide⟩) (atomSpan ⟨5146,by decide⟩) (atomLeft ⟨5146,by decide⟩) (atomRight ⟨5146,by decide⟩) := by
  have hs : atomSpan ⟨5146,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5146,by decide⟩ = (⟨1077202223,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5146,by decide⟩ = (⟨454451507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5146_0_0j0
  · exact n5146_0_0j1
  · exact n5146_0_0j2
  · exact n5146_0_0j3
  · exact n5146_0_0j4
  · exact n5146_0_0j5
  · exact n5146_0_0j6
  · exact n5146_0_0j7
  · exact n5146_0_0j8
  · exact n5146_0_0j9
  · exact n5146_0_0j10
private theorem n5147_0_0j0 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t0
private theorem n5147_0_0j1 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t1
private theorem n5147_0_0j2 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t2
private theorem n5147_0_0j3 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t3
private theorem n5147_0_0j5 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t5
private theorem n5147_0_0j6 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5147_0_0v (fun _ => activeSpan128) n5147_0_0t6
private theorem n5147_0_0j7 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t7
private theorem n5147_0_0j8 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t8
private theorem n5147_0_0j9 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5147_0_0v (by simp) n5147_0_0t9
private theorem n5147_0_0j4 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5147_valid endpointValue5148_valid endpointPass5147_4
private theorem n5147_0_0j10 : SpanFeatureComponent (atomOwner ⟨5147,by decide⟩) 128 (⟨454451507,707788800,by decide,by decide⟩ : ℚ) (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5147_valid endpointValue5148_valid endpointPass5147_10
theorem atomReplay5147 : Numerics.SpanFeatureBounds (atomOwner ⟨5147,by decide⟩) (atomSpan ⟨5147,by decide⟩) (atomLeft ⟨5147,by decide⟩) (atomRight ⟨5147,by decide⟩) := by
  have hs : atomSpan ⟨5147,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5147,by decide⟩ = (⟨454451507,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5147,by decide⟩ = (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5147_0_0j0
  · exact n5147_0_0j1
  · exact n5147_0_0j2
  · exact n5147_0_0j3
  · exact n5147_0_0j4
  · exact n5147_0_0j5
  · exact n5147_0_0j6
  · exact n5147_0_0j7
  · exact n5147_0_0j8
  · exact n5147_0_0j9
  · exact n5147_0_0j10
private theorem n5148_0_0j0 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t0
private theorem n5148_0_0j1 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t1
private theorem n5148_0_0j2 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t2
private theorem n5148_0_0j3 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t3
private theorem n5148_0_0j5 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t5
private theorem n5148_0_0j6 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5148_0_0v (fun _ => activeSpan128) n5148_0_0t6
private theorem n5148_0_0j7 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t7
private theorem n5148_0_0j8 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t8
private theorem n5148_0_0j9 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5148_0_0v (by simp) n5148_0_0t9
private theorem n5148_0_0j4 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5148_valid endpointValue5149_valid endpointPass5148_4
private theorem n5148_0_0j10 : SpanFeatureComponent (atomOwner ⟨5148,by decide⟩) 128 (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) (⟨134656343,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5148_valid endpointValue5149_valid endpointPass5148_10
theorem atomReplay5148 : Numerics.SpanFeatureBounds (atomOwner ⟨5148,by decide⟩) (atomSpan ⟨5148,by decide⟩) (atomLeft ⟨5148,by decide⟩) (atomRight ⟨5148,by decide⟩) := by
  have hs : atomSpan ⟨5148,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5148,by decide⟩ = (⟨29085333139,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5148,by decide⟩ = (⟨134656343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5148_0_0j0
  · exact n5148_0_0j1
  · exact n5148_0_0j2
  · exact n5148_0_0j3
  · exact n5148_0_0j4
  · exact n5148_0_0j5
  · exact n5148_0_0j6
  · exact n5148_0_0j7
  · exact n5148_0_0j8
  · exact n5148_0_0j9
  · exact n5148_0_0j10
private theorem n5149_0_0j0 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t0
private theorem n5149_0_0j1 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t1
private theorem n5149_0_0j2 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t2
private theorem n5149_0_0j3 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t3
private theorem n5149_0_0j5 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t5
private theorem n5149_0_0j6 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5149_0_0v (fun _ => activeSpan128) n5149_0_0t6
private theorem n5149_0_0j7 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t7
private theorem n5149_0_0j8 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t8
private theorem n5149_0_0j9 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5149_0_0v (by simp) n5149_0_0t9
private theorem n5149_0_0j4 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5149_valid endpointValue5150_valid endpointPass5149_4
private theorem n5149_0_0j10 : SpanFeatureComponent (atomOwner ⟨5149,by decide⟩) 128 (⟨134656343,209715200,by decide,by decide⟩ : ℚ) (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5149_valid endpointValue5150_valid endpointPass5149_10
theorem atomReplay5149 : Numerics.SpanFeatureBounds (atomOwner ⟨5149,by decide⟩) (atomSpan ⟨5149,by decide⟩) (atomLeft ⟨5149,by decide⟩) (atomRight ⟨5149,by decide⟩) := by
  have hs : atomSpan ⟨5149,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5149,by decide⟩ = (⟨134656343,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5149,by decide⟩ = (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5149_0_0j0
  · exact n5149_0_0j1
  · exact n5149_0_0j2
  · exact n5149_0_0j3
  · exact n5149_0_0j4
  · exact n5149_0_0j5
  · exact n5149_0_0j6
  · exact n5149_0_0j7
  · exact n5149_0_0j8
  · exact n5149_0_0j9
  · exact n5149_0_0j10
private theorem n5150_0_0j0 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t0
private theorem n5150_0_0j1 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t1
private theorem n5150_0_0j2 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t2
private theorem n5150_0_0j3 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t3
private theorem n5150_0_0j5 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t5
private theorem n5150_0_0j6 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5150_0_0v (fun _ => activeSpan128) n5150_0_0t6
private theorem n5150_0_0j7 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t7
private theorem n5150_0_0j8 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t8
private theorem n5150_0_0j9 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5150_0_0v (by simp) n5150_0_0t9
private theorem n5150_0_0j4 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5150_valid endpointValue5151_valid endpointPass5150_4
private theorem n5150_0_0j10 : SpanFeatureComponent (atomOwner ⟨5150,by decide⟩) 128 (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) (⟨56809853,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5150_valid endpointValue5151_valid endpointPass5150_10
theorem atomReplay5150 : Numerics.SpanFeatureBounds (atomOwner ⟨5150,by decide⟩) (atomSpan ⟨5150,by decide⟩) (atomLeft ⟨5150,by decide⟩) (atomRight ⟨5150,by decide⟩) := by
  have hs : atomSpan ⟨5150,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5150,by decide⟩ = (⟨29086207289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5150,by decide⟩ = (⟨56809853,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5150_0_0j0
  · exact n5150_0_0j1
  · exact n5150_0_0j2
  · exact n5150_0_0j3
  · exact n5150_0_0j4
  · exact n5150_0_0j5
  · exact n5150_0_0j6
  · exact n5150_0_0j7
  · exact n5150_0_0j8
  · exact n5150_0_0j9
  · exact n5150_0_0j10
private theorem n5151_0_0j0 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t0
private theorem n5151_0_0j1 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t1
private theorem n5151_0_0j2 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t2
private theorem n5151_0_0j3 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t3
private theorem n5151_0_0j5 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t5
private theorem n5151_0_0j6 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5151_0_0v (fun _ => activeSpan128) n5151_0_0t6
private theorem n5151_0_0j7 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t7
private theorem n5151_0_0j8 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t8
private theorem n5151_0_0j9 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5151_0_0v (by simp) n5151_0_0t9
private theorem n5151_0_0j4 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5151_valid endpointValue5152_valid endpointPass5151_4
private theorem n5151_0_0j10 : SpanFeatureComponent (atomOwner ⟨5151,by decide⟩) 128 (⟨56809853,88473600,by decide,by decide⟩ : ℚ) (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5151_valid endpointValue5152_valid endpointPass5151_10
theorem atomReplay5151 : Numerics.SpanFeatureBounds (atomOwner ⟨5151,by decide⟩) (atomSpan ⟨5151,by decide⟩) (atomLeft ⟨5151,by decide⟩) (atomRight ⟨5151,by decide⟩) := by
  have hs : atomSpan ⟨5151,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5151,by decide⟩ = (⟨56809853,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5151,by decide⟩ = (⟨1077299349,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5151_0_0j0
  · exact n5151_0_0j1
  · exact n5151_0_0j2
  · exact n5151_0_0j3
  · exact n5151_0_0j4
  · exact n5151_0_0j5
  · exact n5151_0_0j6
  · exact n5151_0_0j7
  · exact n5151_0_0j8
  · exact n5151_0_0j9
  · exact n5151_0_0j10

theorem replayPart160 : CoversIndices AtomReplayed 5120 5152 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5120 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5120
  · intro h
    exact atomReplay5121
  · intro h
    exact atomReplay5122
  · intro h
    exact atomReplay5123
  · intro h
    exact atomReplay5124
  · intro h
    exact atomReplay5125
  · intro h
    exact atomReplay5126
  · intro h
    exact atomReplay5127
  · intro h
    exact atomReplay5128
  · intro h
    exact atomReplay5129
  · intro h
    exact atomReplay5130
  · intro h
    exact atomReplay5131
  · intro h
    exact atomReplay5132
  · intro h
    exact atomReplay5133
  · intro h
    exact atomReplay5134
  · intro h
    exact atomReplay5135
  · intro h
    exact atomReplay5136
  · intro h
    exact atomReplay5137
  · intro h
    exact atomReplay5138
  · intro h
    exact atomReplay5139
  · intro h
    exact atomReplay5140
  · intro h
    exact atomReplay5141
  · intro h
    exact atomReplay5142
  · intro h
    exact atomReplay5143
  · intro h
    exact atomReplay5144
  · intro h
    exact atomReplay5145
  · intro h
    exact atomReplay5146
  · intro h
    exact atomReplay5147
  · intro h
    exact atomReplay5148
  · intro h
    exact atomReplay5149
  · intro h
    exact atomReplay5150
  · intro h
    exact atomReplay5151
end Frankl.CertificateFeature
