import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part216
import Frankl.CertificateFeatureReplay.Part214
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6912_0_0j0 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t0
private theorem n6912_0_0j1 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t1
private theorem n6912_0_0j2 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t2
private theorem n6912_0_0j3 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t3
private theorem n6912_0_0j5 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t5
private theorem n6912_0_0j6 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6912_0_0v (fun _ => activeSpan131) n6912_0_0t6
private theorem n6912_0_0j7 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t7
private theorem n6912_0_0j8 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t8
private theorem n6912_0_0j9 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6912_0_0v (by simp) n6912_0_0t9
private theorem n6912_0_0j4 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6912_valid endpointValue6913_valid endpointPass6912_4
private theorem n6912_0_0j10 : SpanFeatureComponent (atomOwner ⟨6912,by decide⟩) 131 (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6912_valid endpointValue6913_valid endpointPass6912_10
theorem atomReplay6912 : Numerics.SpanFeatureBounds (atomOwner ⟨6912,by decide⟩) (atomSpan ⟨6912,by decide⟩) (atomLeft ⟨6912,by decide⟩) (atomRight ⟨6912,by decide⟩) := by
  have hs : atomSpan ⟨6912,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6912,by decide⟩ = (⟨1100485481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6912,by decide⟩ = (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6912_0_0j0
  · exact n6912_0_0j1
  · exact n6912_0_0j2
  · exact n6912_0_0j3
  · exact n6912_0_0j4
  · exact n6912_0_0j5
  · exact n6912_0_0j6
  · exact n6912_0_0j7
  · exact n6912_0_0j8
  · exact n6912_0_0j9
  · exact n6912_0_0j10
private theorem n6913_0_0j0 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t0
private theorem n6913_0_0j1 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t1
private theorem n6913_0_0j2 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t2
private theorem n6913_0_0j3 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t3
private theorem n6913_0_0j5 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t5
private theorem n6913_0_0j6 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6913_0_0v (fun _ => activeSpan131) n6913_0_0t6
private theorem n6913_0_0j7 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t7
private theorem n6913_0_0j8 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t8
private theorem n6913_0_0j9 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6913_0_0v (by simp) n6913_0_0t9
private theorem n6913_0_0j4 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6913_valid endpointValue6914_valid endpointPass6913_4
private theorem n6913_0_0j10 : SpanFeatureComponent (atomOwner ⟨6913,by decide⟩) 131 (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6913_valid endpointValue6914_valid endpointPass6913_10
theorem atomReplay6913 : Numerics.SpanFeatureBounds (atomOwner ⟨6913,by decide⟩) (atomSpan ⟨6913,by decide⟩) (atomLeft ⟨6913,by decide⟩) (atomRight ⟨6913,by decide⟩) := by
  have hs : atomSpan ⟨6913,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6913,by decide⟩ = (⟨3714182893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6913,by decide⟩ = (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6913_0_0j0
  · exact n6913_0_0j1
  · exact n6913_0_0j2
  · exact n6913_0_0j3
  · exact n6913_0_0j4
  · exact n6913_0_0j5
  · exact n6913_0_0j6
  · exact n6913_0_0j7
  · exact n6913_0_0j8
  · exact n6913_0_0j9
  · exact n6913_0_0j10
private theorem n6914_0_0j0 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t0
private theorem n6914_0_0j1 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t1
private theorem n6914_0_0j2 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t2
private theorem n6914_0_0j3 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t3
private theorem n6914_0_0j5 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t5
private theorem n6914_0_0j6 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6914_0_0v (fun _ => activeSpan131) n6914_0_0t6
private theorem n6914_0_0j7 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t7
private theorem n6914_0_0j8 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t8
private theorem n6914_0_0j9 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6914_0_0v (by simp) n6914_0_0t9
private theorem n6914_0_0j4 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6914_valid endpointValue6915_valid endpointPass6914_4
private theorem n6914_0_0j10 : SpanFeatureComponent (atomOwner ⟨6914,by decide⟩) 131 (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) (⟨2149463,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6914_valid endpointValue6915_valid endpointPass6914_10
theorem atomReplay6914 : Numerics.SpanFeatureBounds (atomOwner ⟨6914,by decide⟩) (atomSpan ⟨6914,by decide⟩) (atomLeft ⟨6914,by decide⟩) (atomRight ⟨6914,by decide⟩) := by
  have hs : atomSpan ⟨6914,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6914,by decide⟩ = (⟨29713819321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6914,by decide⟩ = (⟨2149463,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6914_0_0j0
  · exact n6914_0_0j1
  · exact n6914_0_0j2
  · exact n6914_0_0j3
  · exact n6914_0_0j4
  · exact n6914_0_0j5
  · exact n6914_0_0j6
  · exact n6914_0_0j7
  · exact n6914_0_0j8
  · exact n6914_0_0j9
  · exact n6914_0_0j10
private theorem n6915_0_0j0 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t0
private theorem n6915_0_0j1 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t1
private theorem n6915_0_0j2 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t2
private theorem n6915_0_0j3 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t3
private theorem n6915_0_0j5 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t5
private theorem n6915_0_0j6 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6915_0_0v (fun _ => activeSpan131) n6915_0_0t6
private theorem n6915_0_0j7 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t7
private theorem n6915_0_0j8 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t8
private theorem n6915_0_0j9 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6915_0_0v (by simp) n6915_0_0t9
private theorem n6915_0_0j4 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6915_valid endpointValue6916_valid endpointPass6915_4
private theorem n6915_0_0j10 : SpanFeatureComponent (atomOwner ⟨6915,by decide⟩) 131 (⟨2149463,3276800,by decide,by decide⟩ : ℚ) (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6915_valid endpointValue6916_valid endpointPass6915_10
theorem atomReplay6915 : Numerics.SpanFeatureBounds (atomOwner ⟨6915,by decide⟩) (atomSpan ⟨6915,by decide⟩) (atomLeft ⟨6915,by decide⟩) (atomRight ⟨6915,by decide⟩) := by
  have hs : atomSpan ⟨6915,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6915,by decide⟩ = (⟨2149463,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6915,by decide⟩ = (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6915_0_0j0
  · exact n6915_0_0j1
  · exact n6915_0_0j2
  · exact n6915_0_0j3
  · exact n6915_0_0j4
  · exact n6915_0_0j5
  · exact n6915_0_0j6
  · exact n6915_0_0j7
  · exact n6915_0_0j8
  · exact n6915_0_0j9
  · exact n6915_0_0j10
private theorem n6916_0_0j0 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t0
private theorem n6916_0_0j1 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t1
private theorem n6916_0_0j2 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t2
private theorem n6916_0_0j3 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t3
private theorem n6916_0_0j5 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t5
private theorem n6916_0_0j6 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6916_0_0v (fun _ => activeSpan131) n6916_0_0t6
private theorem n6916_0_0j7 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t7
private theorem n6916_0_0j8 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t8
private theorem n6916_0_0j9 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6916_0_0v (by simp) n6916_0_0t9
private theorem n6916_0_0j4 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6916_valid endpointValue6917_valid endpointPass6916_4
private theorem n6916_0_0j10 : SpanFeatureComponent (atomOwner ⟨6916,by decide⟩) 131 (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6916_valid endpointValue6917_valid endpointPass6916_10
theorem atomReplay6916 : Numerics.SpanFeatureBounds (atomOwner ⟨6916,by decide⟩) (atomSpan ⟨6916,by decide⟩) (atomLeft ⟨6916,by decide⟩) (atomRight ⟨6916,by decide⟩) := by
  have hs : atomSpan ⟨6916,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6916,by decide⟩ = (⟨29714534711,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6916,by decide⟩ = (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6916_0_0j0
  · exact n6916_0_0j1
  · exact n6916_0_0j2
  · exact n6916_0_0j3
  · exact n6916_0_0j4
  · exact n6916_0_0j5
  · exact n6916_0_0j6
  · exact n6916_0_0j7
  · exact n6916_0_0j8
  · exact n6916_0_0j9
  · exact n6916_0_0j10
private theorem n6917_0_0j0 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t0
private theorem n6917_0_0j1 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t1
private theorem n6917_0_0j2 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t2
private theorem n6917_0_0j3 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t3
private theorem n6917_0_0j5 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t5
private theorem n6917_0_0j6 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6917_0_0v (fun _ => activeSpan131) n6917_0_0t6
private theorem n6917_0_0j7 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t7
private theorem n6917_0_0j8 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t8
private theorem n6917_0_0j9 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6917_0_0v (by simp) n6917_0_0t9
private theorem n6917_0_0j4 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6917_valid endpointValue6918_valid endpointPass6917_4
private theorem n6917_0_0j10 : SpanFeatureComponent (atomOwner ⟨6917,by decide⟩) 131 (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6917_valid endpointValue6918_valid endpointPass6917_10
theorem atomReplay6917 : Numerics.SpanFeatureBounds (atomOwner ⟨6917,by decide⟩) (atomSpan ⟨6917,by decide⟩) (atomLeft ⟨6917,by decide⟩) (atomRight ⟨6917,by decide⟩) := by
  have hs : atomSpan ⟨6917,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6917,by decide⟩ = (⟨3714361739,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6917,by decide⟩ = (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6917_0_0j0
  · exact n6917_0_0j1
  · exact n6917_0_0j2
  · exact n6917_0_0j3
  · exact n6917_0_0j4
  · exact n6917_0_0j5
  · exact n6917_0_0j6
  · exact n6917_0_0j7
  · exact n6917_0_0j8
  · exact n6917_0_0j9
  · exact n6917_0_0j10
private theorem n6918_0_0j0 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t0
private theorem n6918_0_0j1 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t1
private theorem n6918_0_0j2 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t2
private theorem n6918_0_0j3 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t3
private theorem n6918_0_0j5 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t5
private theorem n6918_0_0j6 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6918_0_0v (fun _ => activeSpan131) n6918_0_0t6
private theorem n6918_0_0j7 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t7
private theorem n6918_0_0j8 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t8
private theorem n6918_0_0j9 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6918_0_0v (by simp) n6918_0_0t9
private theorem n6918_0_0j4 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6918_valid endpointValue6919_valid endpointPass6918_4
private theorem n6918_0_0j10 : SpanFeatureComponent (atomOwner ⟨6918,by decide⟩) 131 (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) (⟨464306489,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6918_valid endpointValue6919_valid endpointPass6918_10
theorem atomReplay6918 : Numerics.SpanFeatureBounds (atomOwner ⟨6918,by decide⟩) (atomSpan ⟨6918,by decide⟩) (atomLeft ⟨6918,by decide⟩) (atomRight ⟨6918,by decide⟩) := by
  have hs : atomSpan ⟨6918,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6918,by decide⟩ = (⟨1100564967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6918,by decide⟩ = (⟨464306489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6918_0_0j0
  · exact n6918_0_0j1
  · exact n6918_0_0j2
  · exact n6918_0_0j3
  · exact n6918_0_0j4
  · exact n6918_0_0j5
  · exact n6918_0_0j6
  · exact n6918_0_0j7
  · exact n6918_0_0j8
  · exact n6918_0_0j9
  · exact n6918_0_0j10
private theorem n6919_0_0j0 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t0
private theorem n6919_0_0j1 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t1
private theorem n6919_0_0j2 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t2
private theorem n6919_0_0j3 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t3
private theorem n6919_0_0j5 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t5
private theorem n6919_0_0j6 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6919_0_0v (fun _ => activeSpan131) n6919_0_0t6
private theorem n6919_0_0j7 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t7
private theorem n6919_0_0j8 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t8
private theorem n6919_0_0j9 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6919_0_0v (by simp) n6919_0_0t9
private theorem n6919_0_0j4 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6919_valid endpointValue6920_valid endpointPass6919_4
private theorem n6919_0_0j10 : SpanFeatureComponent (atomOwner ⟨6919,by decide⟩) 131 (⟨464306489,707788800,by decide,by decide⟩ : ℚ) (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6919_valid endpointValue6920_valid endpointPass6919_10
theorem atomReplay6919 : Numerics.SpanFeatureBounds (atomOwner ⟨6919,by decide⟩) (atomSpan ⟨6919,by decide⟩) (atomLeft ⟨6919,by decide⟩) (atomRight ⟨6919,by decide⟩) := by
  have hs : atomSpan ⟨6919,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6919,by decide⟩ = (⟨464306489,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6919,by decide⟩ = (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6919_0_0j0
  · exact n6919_0_0j1
  · exact n6919_0_0j2
  · exact n6919_0_0j3
  · exact n6919_0_0j4
  · exact n6919_0_0j5
  · exact n6919_0_0j6
  · exact n6919_0_0j7
  · exact n6919_0_0j8
  · exact n6919_0_0j9
  · exact n6919_0_0j10
private theorem n6920_0_0j0 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t0
private theorem n6920_0_0j1 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t1
private theorem n6920_0_0j2 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t2
private theorem n6920_0_0j3 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t3
private theorem n6920_0_0j5 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t5
private theorem n6920_0_0j6 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6920_0_0v (fun _ => activeSpan131) n6920_0_0t6
private theorem n6920_0_0j7 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t7
private theorem n6920_0_0j8 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t8
private theorem n6920_0_0j9 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6920_0_0v (by simp) n6920_0_0t9
private theorem n6920_0_0j4 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6920_valid endpointValue6921_valid endpointPass6920_4
private theorem n6920_0_0j10 : SpanFeatureComponent (atomOwner ⟨6920,by decide⟩) 131 (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) (⟨137575651,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6920_valid endpointValue6921_valid endpointPass6920_10
theorem atomReplay6920 : Numerics.SpanFeatureBounds (atomOwner ⟨6920,by decide⟩) (atomSpan ⟨6920,by decide⟩) (atomLeft ⟨6920,by decide⟩) (atomRight ⟨6920,by decide⟩) := by
  have hs : atomSpan ⟨6920,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6920,by decide⟩ = (⟨29715977467,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6920,by decide⟩ = (⟨137575651,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6920_0_0j0
  · exact n6920_0_0j1
  · exact n6920_0_0j2
  · exact n6920_0_0j3
  · exact n6920_0_0j4
  · exact n6920_0_0j5
  · exact n6920_0_0j6
  · exact n6920_0_0j7
  · exact n6920_0_0j8
  · exact n6920_0_0j9
  · exact n6920_0_0j10
private theorem n6921_0_0j0 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t0
private theorem n6921_0_0j1 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t1
private theorem n6921_0_0j2 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t2
private theorem n6921_0_0j3 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t3
private theorem n6921_0_0j5 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t5
private theorem n6921_0_0j6 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6921_0_0v (fun _ => activeSpan131) n6921_0_0t6
private theorem n6921_0_0j7 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t7
private theorem n6921_0_0j8 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t8
private theorem n6921_0_0j9 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6921_0_0v (by simp) n6921_0_0t9
private theorem n6921_0_0j4 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6921_valid endpointValue6922_valid endpointPass6921_4
private theorem n6921_0_0j10 : SpanFeatureComponent (atomOwner ⟨6921,by decide⟩) 131 (⟨137575651,209715200,by decide,by decide⟩ : ℚ) (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6921_valid endpointValue6922_valid endpointPass6921_10
theorem atomReplay6921 : Numerics.SpanFeatureBounds (atomOwner ⟨6921,by decide⟩) (atomSpan ⟨6921,by decide⟩) (atomLeft ⟨6921,by decide⟩) (atomRight ⟨6921,by decide⟩) := by
  have hs : atomSpan ⟨6921,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6921,by decide⟩ = (⟨137575651,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6921,by decide⟩ = (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6921_0_0j0
  · exact n6921_0_0j1
  · exact n6921_0_0j2
  · exact n6921_0_0j3
  · exact n6921_0_0j4
  · exact n6921_0_0j5
  · exact n6921_0_0j6
  · exact n6921_0_0j7
  · exact n6921_0_0j8
  · exact n6921_0_0j9
  · exact n6921_0_0j10
private theorem n6922_0_0j0 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t0
private theorem n6922_0_0j1 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t1
private theorem n6922_0_0j2 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t2
private theorem n6922_0_0j3 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t3
private theorem n6922_0_0j5 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t5
private theorem n6922_0_0j6 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6922_0_0v (fun _ => activeSpan131) n6922_0_0t6
private theorem n6922_0_0j7 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t7
private theorem n6922_0_0j8 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t8
private theorem n6922_0_0j9 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6922_0_0v (by simp) n6922_0_0t9
private theorem n6922_0_0j4 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6922_valid endpointValue6923_valid endpointPass6922_4
private theorem n6922_0_0j10 : SpanFeatureComponent (atomOwner ⟨6922,by decide⟩) 131 (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) (⟨906893,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6922_valid endpointValue6923_valid endpointPass6922_10
theorem atomReplay6922 : Numerics.SpanFeatureBounds (atomOwner ⟨6922,by decide⟩) (atomSpan ⟨6922,by decide⟩) (atomLeft ⟨6922,by decide⟩) (atomRight ⟨6922,by decide⟩) := by
  have hs : atomSpan ⟨6922,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6922,by decide⟩ = (⟨29716704737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6922,by decide⟩ = (⟨906893,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6922_0_0j0
  · exact n6922_0_0j1
  · exact n6922_0_0j2
  · exact n6922_0_0j3
  · exact n6922_0_0j4
  · exact n6922_0_0j5
  · exact n6922_0_0j6
  · exact n6922_0_0j7
  · exact n6922_0_0j8
  · exact n6922_0_0j9
  · exact n6922_0_0j10
private theorem n6923_0_0j0 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t0
private theorem n6923_0_0j1 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t1
private theorem n6923_0_0j2 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t2
private theorem n6923_0_0j3 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t3
private theorem n6923_0_0j5 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t5
private theorem n6923_0_0j6 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6923_0_0v (fun _ => activeSpan131) n6923_0_0t6
private theorem n6923_0_0j7 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t7
private theorem n6923_0_0j8 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t8
private theorem n6923_0_0j9 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6923_0_0v (by simp) n6923_0_0t9
private theorem n6923_0_0j4 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6923_valid endpointValue6924_valid endpointPass6923_4
private theorem n6923_0_0j10 : SpanFeatureComponent (atomOwner ⟨6923,by decide⟩) 131 (⟨906893,1382400,by decide,by decide⟩ : ℚ) (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6923_valid endpointValue6924_valid endpointPass6923_10
theorem atomReplay6923 : Numerics.SpanFeatureBounds (atomOwner ⟨6923,by decide⟩) (atomSpan ⟨6923,by decide⟩) (atomLeft ⟨6923,by decide⟩) (atomRight ⟨6923,by decide⟩) := by
  have hs : atomSpan ⟨6923,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6923,by decide⟩ = (⟨906893,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6923,by decide⟩ = (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6923_0_0j0
  · exact n6923_0_0j1
  · exact n6923_0_0j2
  · exact n6923_0_0j3
  · exact n6923_0_0j4
  · exact n6923_0_0j5
  · exact n6923_0_0j6
  · exact n6923_0_0j7
  · exact n6923_0_0j8
  · exact n6923_0_0j9
  · exact n6923_0_0j10
private theorem n6924_0_0j0 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t0
private theorem n6924_0_0j1 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t1
private theorem n6924_0_0j2 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t2
private theorem n6924_0_0j3 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t3
private theorem n6924_0_0j5 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t5
private theorem n6924_0_0j6 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6924_0_0v (fun _ => activeSpan131) n6924_0_0t6
private theorem n6924_0_0j7 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t7
private theorem n6924_0_0j8 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t8
private theorem n6924_0_0j9 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6924_0_0v (by simp) n6924_0_0t9
private theorem n6924_0_0j4 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6924_valid endpointValue6925_valid endpointPass6924_4
private theorem n6924_0_0j10 : SpanFeatureComponent (atomOwner ⟨6924,by decide⟩) 131 (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6924_valid endpointValue6925_valid endpointPass6924_10
theorem atomReplay6924 : Numerics.SpanFeatureBounds (atomOwner ⟨6924,by decide⟩) (atomSpan ⟨6924,by decide⟩) (atomLeft ⟨6924,by decide⟩) (atomRight ⟨6924,by decide⟩) := by
  have hs : atomSpan ⟨6924,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6924,by decide⟩ = (⟨1100645773,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6924,by decide⟩ = (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6924_0_0j0
  · exact n6924_0_0j1
  · exact n6924_0_0j2
  · exact n6924_0_0j3
  · exact n6924_0_0j4
  · exact n6924_0_0j5
  · exact n6924_0_0j6
  · exact n6924_0_0j7
  · exact n6924_0_0j8
  · exact n6924_0_0j9
  · exact n6924_0_0j10
private theorem n6925_0_0j0 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t0
private theorem n6925_0_0j1 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t1
private theorem n6925_0_0j2 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t2
private theorem n6925_0_0j3 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t3
private theorem n6925_0_0j5 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t5
private theorem n6925_0_0j6 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6925_0_0v (fun _ => activeSpan131) n6925_0_0t6
private theorem n6925_0_0j7 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t7
private theorem n6925_0_0j8 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t8
private theorem n6925_0_0j9 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6925_0_0v (by simp) n6925_0_0t9
private theorem n6925_0_0j4 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6925_valid endpointValue6926_valid endpointPass6925_4
private theorem n6925_0_0j10 : SpanFeatureComponent (atomOwner ⟨6925,by decide⟩) 131 (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6925_valid endpointValue6926_valid endpointPass6925_10
theorem atomReplay6925 : Numerics.SpanFeatureBounds (atomOwner ⟨6925,by decide⟩) (atomSpan ⟨6925,by decide⟩) (atomLeft ⟨6925,by decide⟩) (atomRight ⟨6925,by decide⟩) := by
  have hs : atomSpan ⟨6925,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6925,by decide⟩ = (⟨3714725359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6925,by decide⟩ = (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6925_0_0j0
  · exact n6925_0_0j1
  · exact n6925_0_0j2
  · exact n6925_0_0j3
  · exact n6925_0_0j4
  · exact n6925_0_0j5
  · exact n6925_0_0j6
  · exact n6925_0_0j7
  · exact n6925_0_0j8
  · exact n6925_0_0j9
  · exact n6925_0_0j10
private theorem n6926_0_0j0 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t0
private theorem n6926_0_0j1 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t1
private theorem n6926_0_0j2 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t2
private theorem n6926_0_0j3 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t3
private theorem n6926_0_0j5 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t5
private theorem n6926_0_0j6 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6926_0_0v (fun _ => activeSpan131) n6926_0_0t6
private theorem n6926_0_0j7 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t7
private theorem n6926_0_0j8 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t8
private theorem n6926_0_0j9 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6926_0_0v (by simp) n6926_0_0t9
private theorem n6926_0_0j4 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6926_valid endpointValue6927_valid endpointPass6926_4
private theorem n6926_0_0j10 : SpanFeatureComponent (atomOwner ⟨6926,by decide⟩) 131 (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) (⟨17198229,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6926_valid endpointValue6927_valid endpointPass6926_10
theorem atomReplay6926 : Numerics.SpanFeatureBounds (atomOwner ⟨6926,by decide⟩) (atomSpan ⟨6926,by decide⟩) (atomLeft ⟨6926,by decide⟩) (atomRight ⟨6926,by decide⟩) := by
  have hs : atomSpan ⟨6926,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6926,by decide⟩ = (⟨29718170821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6926,by decide⟩ = (⟨17198229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6926_0_0j0
  · exact n6926_0_0j1
  · exact n6926_0_0j2
  · exact n6926_0_0j3
  · exact n6926_0_0j4
  · exact n6926_0_0j5
  · exact n6926_0_0j6
  · exact n6926_0_0j7
  · exact n6926_0_0j8
  · exact n6926_0_0j9
  · exact n6926_0_0j10
private theorem n6927_0_0j0 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t0
private theorem n6927_0_0j1 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t1
private theorem n6927_0_0j2 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t2
private theorem n6927_0_0j3 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t3
private theorem n6927_0_0j5 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t5
private theorem n6927_0_0j6 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6927_0_0v (fun _ => activeSpan131) n6927_0_0t6
private theorem n6927_0_0j7 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t7
private theorem n6927_0_0j8 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t8
private theorem n6927_0_0j9 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6927_0_0v (by simp) n6927_0_0t9
private theorem n6927_0_0j4 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6927_valid endpointValue6928_valid endpointPass6927_4
private theorem n6927_0_0j10 : SpanFeatureComponent (atomOwner ⟨6927,by decide⟩) 131 (⟨17198229,26214400,by decide,by decide⟩ : ℚ) (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6927_valid endpointValue6928_valid endpointPass6927_10
theorem atomReplay6927 : Numerics.SpanFeatureBounds (atomOwner ⟨6927,by decide⟩) (atomSpan ⟨6927,by decide⟩) (atomLeft ⟨6927,by decide⟩) (atomRight ⟨6927,by decide⟩) := by
  have hs : atomSpan ⟨6927,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6927,by decide⟩ = (⟨17198229,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6927,by decide⟩ = (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6927_0_0j0
  · exact n6927_0_0j1
  · exact n6927_0_0j2
  · exact n6927_0_0j3
  · exact n6927_0_0j4
  · exact n6927_0_0j5
  · exact n6927_0_0j6
  · exact n6927_0_0j7
  · exact n6927_0_0j8
  · exact n6927_0_0j9
  · exact n6927_0_0j10
private theorem n6928_0_0j0 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t0
private theorem n6928_0_0j1 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t1
private theorem n6928_0_0j2 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t2
private theorem n6928_0_0j3 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t3
private theorem n6928_0_0j5 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t5
private theorem n6928_0_0j6 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6928_0_0v (fun _ => activeSpan131) n6928_0_0t6
private theorem n6928_0_0j7 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t7
private theorem n6928_0_0j8 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t8
private theorem n6928_0_0j9 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6928_0_0v (by simp) n6928_0_0t9
private theorem n6928_0_0j4 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6928_valid endpointValue6929_valid endpointPass6928_4
private theorem n6928_0_0j10 : SpanFeatureComponent (atomOwner ⟨6928,by decide⟩) 131 (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6928_valid endpointValue6929_valid endpointPass6928_10
theorem atomReplay6928 : Numerics.SpanFeatureBounds (atomOwner ⟨6928,by decide⟩) (atomSpan ⟨6928,by decide⟩) (atomLeft ⟨6928,by decide⟩) (atomRight ⟨6928,by decide⟩) := by
  have hs : atomSpan ⟨6928,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6928,by decide⟩ = (⟨29718909539,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6928,by decide⟩ = (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6928_0_0j0
  · exact n6928_0_0j1
  · exact n6928_0_0j2
  · exact n6928_0_0j3
  · exact n6928_0_0j4
  · exact n6928_0_0j5
  · exact n6928_0_0j6
  · exact n6928_0_0j7
  · exact n6928_0_0j8
  · exact n6928_0_0j9
  · exact n6928_0_0j10
private theorem n6929_0_0j0 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t0
private theorem n6929_0_0j1 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t1
private theorem n6929_0_0j2 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t2
private theorem n6929_0_0j3 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t3
private theorem n6929_0_0j5 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t5
private theorem n6929_0_0j6 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6929_0_0v (fun _ => activeSpan131) n6929_0_0t6
private theorem n6929_0_0j7 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t7
private theorem n6929_0_0j8 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t8
private theorem n6929_0_0j9 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6929_0_0v (by simp) n6929_0_0t9
private theorem n6929_0_0j4 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6929_valid endpointValue6930_valid endpointPass6929_4
private theorem n6929_0_0j10 : SpanFeatureComponent (atomOwner ⟨6929,by decide⟩) 131 (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6929_valid endpointValue6930_valid endpointPass6929_10
theorem atomReplay6929 : Numerics.SpanFeatureBounds (atomOwner ⟨6929,by decide⟩) (atomSpan ⟨6929,by decide⟩) (atomLeft ⟨6929,by decide⟩) (atomRight ⟨6929,by decide⟩) := by
  have hs : atomSpan ⟨6929,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6929,by decide⟩ = (⟨3714910037,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6929,by decide⟩ = (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6929_0_0j0
  · exact n6929_0_0j1
  · exact n6929_0_0j2
  · exact n6929_0_0j3
  · exact n6929_0_0j4
  · exact n6929_0_0j5
  · exact n6929_0_0j6
  · exact n6929_0_0j7
  · exact n6929_0_0j8
  · exact n6929_0_0j9
  · exact n6929_0_0j10
private theorem n6930_0_0j0 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t0
private theorem n6930_0_0j1 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t1
private theorem n6930_0_0j2 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t2
private theorem n6930_0_0j3 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t3
private theorem n6930_0_0j5 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t5
private theorem n6930_0_0j6 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6930_0_0v (fun _ => activeSpan131) n6930_0_0t6
private theorem n6930_0_0j7 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t7
private theorem n6930_0_0j8 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t8
private theorem n6930_0_0j9 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6930_0_0v (by simp) n6930_0_0t9
private theorem n6930_0_0j4 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6930_valid endpointValue6931_valid endpointPass6930_4
private theorem n6930_0_0j10 : SpanFeatureComponent (atomOwner ⟨6930,by decide⟩) 131 (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) (⟨58046923,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6930_valid endpointValue6931_valid endpointPass6930_10
theorem atomReplay6930 : Numerics.SpanFeatureBounds (atomOwner ⟨6930,by decide⟩) (atomSpan ⟨6930,by decide⟩) (atomLeft ⟨6930,by decide⟩) (atomRight ⟨6930,by decide⟩) := by
  have hs : atomSpan ⟨6930,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6930,by decide⟩ = (⟨1100727851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6930,by decide⟩ = (⟨58046923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6930_0_0j0
  · exact n6930_0_0j1
  · exact n6930_0_0j2
  · exact n6930_0_0j3
  · exact n6930_0_0j4
  · exact n6930_0_0j5
  · exact n6930_0_0j6
  · exact n6930_0_0j7
  · exact n6930_0_0j8
  · exact n6930_0_0j9
  · exact n6930_0_0j10
private theorem n6931_0_0j0 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t0
private theorem n6931_0_0j1 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t1
private theorem n6931_0_0j2 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t2
private theorem n6931_0_0j3 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t3
private theorem n6931_0_0j5 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t5
private theorem n6931_0_0j6 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6931_0_0v (fun _ => activeSpan131) n6931_0_0t6
private theorem n6931_0_0j7 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t7
private theorem n6931_0_0j8 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t8
private theorem n6931_0_0j9 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6931_0_0v (by simp) n6931_0_0t9
private theorem n6931_0_0j4 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6931_valid endpointValue6932_valid endpointPass6931_4
private theorem n6931_0_0j10 : SpanFeatureComponent (atomOwner ⟨6931,by decide⟩) 131 (⟨58046923,88473600,by decide,by decide⟩ : ℚ) (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6931_valid endpointValue6932_valid endpointPass6931_10
theorem atomReplay6931 : Numerics.SpanFeatureBounds (atomOwner ⟨6931,by decide⟩) (atomSpan ⟨6931,by decide⟩) (atomLeft ⟨6931,by decide⟩) (atomRight ⟨6931,by decide⟩) := by
  have hs : atomSpan ⟨6931,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6931,by decide⟩ = (⟨58046923,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6931,by decide⟩ = (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6931_0_0j0
  · exact n6931_0_0j1
  · exact n6931_0_0j2
  · exact n6931_0_0j3
  · exact n6931_0_0j4
  · exact n6931_0_0j5
  · exact n6931_0_0j6
  · exact n6931_0_0j7
  · exact n6931_0_0j8
  · exact n6931_0_0j9
  · exact n6931_0_0j10
private theorem n6932_0_0j0 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t0
private theorem n6932_0_0j1 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t1
private theorem n6932_0_0j2 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t2
private theorem n6932_0_0j3 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t3
private theorem n6932_0_0j5 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t5
private theorem n6932_0_0j6 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6932_0_0v (fun _ => activeSpan131) n6932_0_0t6
private theorem n6932_0_0j7 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t7
private theorem n6932_0_0j8 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t8
private theorem n6932_0_0j9 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6932_0_0v (by simp) n6932_0_0t9
private theorem n6932_0_0j4 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6932_valid endpointValue6933_valid endpointPass6932_4
private theorem n6932_0_0j10 : SpanFeatureComponent (atomOwner ⟨6932,by decide⟩) 131 (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) (⟨137596169,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6932_valid endpointValue6933_valid endpointPass6932_10
theorem atomReplay6932 : Numerics.SpanFeatureBounds (atomOwner ⟨6932,by decide⟩) (atomSpan ⟨6932,by decide⟩) (atomLeft ⟨6932,by decide⟩) (atomRight ⟨6932,by decide⟩) := by
  have hs : atomSpan ⟨6932,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6932,by decide⟩ = (⟨29720398087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6932,by decide⟩ = (⟨137596169,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6932_0_0j0
  · exact n6932_0_0j1
  · exact n6932_0_0j2
  · exact n6932_0_0j3
  · exact n6932_0_0j4
  · exact n6932_0_0j5
  · exact n6932_0_0j6
  · exact n6932_0_0j7
  · exact n6932_0_0j8
  · exact n6932_0_0j9
  · exact n6932_0_0j10
private theorem n6933_0_0j0 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t0
private theorem n6933_0_0j1 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t1
private theorem n6933_0_0j2 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t2
private theorem n6933_0_0j3 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t3
private theorem n6933_0_0j5 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t5
private theorem n6933_0_0j6 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6933_0_0v (fun _ => activeSpan131) n6933_0_0t6
private theorem n6933_0_0j7 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t7
private theorem n6933_0_0j8 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t8
private theorem n6933_0_0j9 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6933_0_0v (by simp) n6933_0_0t9
private theorem n6933_0_0j4 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6933_valid endpointValue6934_valid endpointPass6933_4
private theorem n6933_0_0j10 : SpanFeatureComponent (atomOwner ⟨6933,by decide⟩) 131 (⟨137596169,209715200,by decide,by decide⟩ : ℚ) (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6933_valid endpointValue6934_valid endpointPass6933_10
theorem atomReplay6933 : Numerics.SpanFeatureBounds (atomOwner ⟨6933,by decide⟩) (atomSpan ⟨6933,by decide⟩) (atomLeft ⟨6933,by decide⟩) (atomRight ⟨6933,by decide⟩) := by
  have hs : atomSpan ⟨6933,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6933,by decide⟩ = (⟨137596169,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6933,by decide⟩ = (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6933_0_0j0
  · exact n6933_0_0j1
  · exact n6933_0_0j2
  · exact n6933_0_0j3
  · exact n6933_0_0j4
  · exact n6933_0_0j5
  · exact n6933_0_0j6
  · exact n6933_0_0j7
  · exact n6933_0_0j8
  · exact n6933_0_0j9
  · exact n6933_0_0j10
private theorem n6934_0_0j0 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t0
private theorem n6934_0_0j1 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t1
private theorem n6934_0_0j2 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t2
private theorem n6934_0_0j3 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t3
private theorem n6934_0_0j5 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t5
private theorem n6934_0_0j6 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6934_0_0v (fun _ => activeSpan131) n6934_0_0t6
private theorem n6934_0_0j7 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t7
private theorem n6934_0_0j8 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t8
private theorem n6934_0_0j9 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6934_0_0v (by simp) n6934_0_0t9
private theorem n6934_0_0j4 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6934_valid endpointValue6935_valid endpointPass6934_4
private theorem n6934_0_0j10 : SpanFeatureComponent (atomOwner ⟨6934,by decide⟩) 131 (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) (⟨464398813,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6934_valid endpointValue6935_valid endpointPass6934_10
theorem atomReplay6934 : Numerics.SpanFeatureBounds (atomOwner ⟨6934,by decide⟩) (atomSpan ⟨6934,by decide⟩) (atomLeft ⟨6934,by decide⟩) (atomRight ⟨6934,by decide⟩) := by
  have hs : atomSpan ⟨6934,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6934,by decide⟩ = (⟨29721147821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6934,by decide⟩ = (⟨464398813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6934_0_0j0
  · exact n6934_0_0j1
  · exact n6934_0_0j2
  · exact n6934_0_0j3
  · exact n6934_0_0j4
  · exact n6934_0_0j5
  · exact n6934_0_0j6
  · exact n6934_0_0j7
  · exact n6934_0_0j8
  · exact n6934_0_0j9
  · exact n6934_0_0j10
private theorem n6935_0_0j0 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t0
private theorem n6935_0_0j1 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t1
private theorem n6935_0_0j2 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t2
private theorem n6935_0_0j3 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t3
private theorem n6935_0_0j5 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t5
private theorem n6935_0_0j6 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6935_0_0v (fun _ => activeSpan131) n6935_0_0t6
private theorem n6935_0_0j7 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t7
private theorem n6935_0_0j8 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t8
private theorem n6935_0_0j9 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6935_0_0v (by simp) n6935_0_0t9
private theorem n6935_0_0j4 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6935_valid endpointValue6936_valid endpointPass6935_4
private theorem n6935_0_0j10 : SpanFeatureComponent (atomOwner ⟨6935,by decide⟩) 131 (⟨464398813,707788800,by decide,by decide⟩ : ℚ) (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6935_valid endpointValue6936_valid endpointPass6935_10
theorem atomReplay6935 : Numerics.SpanFeatureBounds (atomOwner ⟨6935,by decide⟩) (atomSpan ⟨6935,by decide⟩) (atomLeft ⟨6935,by decide⟩) (atomRight ⟨6935,by decide⟩) := by
  have hs : atomSpan ⟨6935,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6935,by decide⟩ = (⟨464398813,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6935,by decide⟩ = (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6935_0_0j0
  · exact n6935_0_0j1
  · exact n6935_0_0j2
  · exact n6935_0_0j3
  · exact n6935_0_0j4
  · exact n6935_0_0j5
  · exact n6935_0_0j6
  · exact n6935_0_0j7
  · exact n6935_0_0j8
  · exact n6935_0_0j9
  · exact n6935_0_0j10
private theorem n6936_0_0j0 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t0
private theorem n6936_0_0j1 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t1
private theorem n6936_0_0j2 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t2
private theorem n6936_0_0j3 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t3
private theorem n6936_0_0j5 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t5
private theorem n6936_0_0j6 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6936_0_0v (fun _ => activeSpan131) n6936_0_0t6
private theorem n6936_0_0j7 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t7
private theorem n6936_0_0j8 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t8
private theorem n6936_0_0j9 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6936_0_0v (by simp) n6936_0_0t9
private theorem n6936_0_0j4 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6936_valid endpointValue6937_valid endpointPass6936_4
private theorem n6936_0_0j10 : SpanFeatureComponent (atomOwner ⟨6936,by decide⟩) 131 (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6936_valid endpointValue6937_valid endpointPass6936_10
theorem atomReplay6936 : Numerics.SpanFeatureBounds (atomOwner ⟨6936,by decide⟩) (atomSpan ⟨6936,by decide⟩) (atomLeft ⟨6936,by decide⟩) (atomRight ⟨6936,by decide⟩) := by
  have hs : atomSpan ⟨6936,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6936,by decide⟩ = (⟨1100811153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6936,by decide⟩ = (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6936_0_0j0
  · exact n6936_0_0j1
  · exact n6936_0_0j2
  · exact n6936_0_0j3
  · exact n6936_0_0j4
  · exact n6936_0_0j5
  · exact n6936_0_0j6
  · exact n6936_0_0j7
  · exact n6936_0_0j8
  · exact n6936_0_0j9
  · exact n6936_0_0j10
private theorem n6937_0_0j0 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t0
private theorem n6937_0_0j1 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t1
private theorem n6937_0_0j2 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t2
private theorem n6937_0_0j3 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t3
private theorem n6937_0_0j5 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t5
private theorem n6937_0_0j6 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6937_0_0v (fun _ => activeSpan131) n6937_0_0t6
private theorem n6937_0_0j7 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t7
private theorem n6937_0_0j8 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t8
private theorem n6937_0_0j9 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6937_0_0v (by simp) n6937_0_0t9
private theorem n6937_0_0j4 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6937_valid endpointValue6938_valid endpointPass6937_4
private theorem n6937_0_0j10 : SpanFeatureComponent (atomOwner ⟨6937,by decide⟩) 131 (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6937_valid endpointValue6938_valid endpointPass6937_10
theorem atomReplay6937 : Numerics.SpanFeatureBounds (atomOwner ⟨6937,by decide⟩) (atomSpan ⟨6937,by decide⟩) (atomLeft ⟨6937,by decide⟩) (atomRight ⟨6937,by decide⟩) := by
  have hs : atomSpan ⟨6937,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6937,by decide⟩ = (⟨3715284889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6937,by decide⟩ = (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6937_0_0j0
  · exact n6937_0_0j1
  · exact n6937_0_0j2
  · exact n6937_0_0j3
  · exact n6937_0_0j4
  · exact n6937_0_0j5
  · exact n6937_0_0j6
  · exact n6937_0_0j7
  · exact n6937_0_0j8
  · exact n6937_0_0j9
  · exact n6937_0_0j10
private theorem n6938_0_0j0 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t0
private theorem n6938_0_0j1 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t1
private theorem n6938_0_0j2 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t2
private theorem n6938_0_0j3 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t3
private theorem n6938_0_0j5 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t5
private theorem n6938_0_0j6 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6938_0_0v (fun _ => activeSpan131) n6938_0_0t6
private theorem n6938_0_0j7 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t7
private theorem n6938_0_0j8 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t8
private theorem n6938_0_0j9 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6938_0_0v (by simp) n6938_0_0t9
private theorem n6938_0_0j4 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6938_valid endpointValue6939_valid endpointPass6938_4
private theorem n6938_0_0j10 : SpanFeatureComponent (atomOwner ⟨6938,by decide⟩) 131 (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) (⟨268763,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6938_valid endpointValue6939_valid endpointPass6938_10
theorem atomReplay6938 : Numerics.SpanFeatureBounds (atomOwner ⟨6938,by decide⟩) (atomSpan ⟨6938,by decide⟩) (atomLeft ⟨6938,by decide⟩) (atomRight ⟨6938,by decide⟩) := by
  have hs : atomSpan ⟨6938,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6938,by decide⟩ = (⟨29722657969,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6938,by decide⟩ = (⟨268763,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6938_0_0j0
  · exact n6938_0_0j1
  · exact n6938_0_0j2
  · exact n6938_0_0j3
  · exact n6938_0_0j4
  · exact n6938_0_0j5
  · exact n6938_0_0j6
  · exact n6938_0_0j7
  · exact n6938_0_0j8
  · exact n6938_0_0j9
  · exact n6938_0_0j10
private theorem n6939_0_0j0 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t0
private theorem n6939_0_0j1 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t1
private theorem n6939_0_0j2 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t2
private theorem n6939_0_0j3 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t3
private theorem n6939_0_0j5 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t5
private theorem n6939_0_0j6 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6939_0_0v (fun _ => activeSpan131) n6939_0_0t6
private theorem n6939_0_0j7 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t7
private theorem n6939_0_0j8 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t8
private theorem n6939_0_0j9 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6939_0_0v (by simp) n6939_0_0t9
private theorem n6939_0_0j4 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6939_valid endpointValue6940_valid endpointPass6939_4
private theorem n6939_0_0j10 : SpanFeatureComponent (atomOwner ⟨6939,by decide⟩) 131 (⟨268763,409600,by decide,by decide⟩ : ℚ) (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6939_valid endpointValue6940_valid endpointPass6939_10
theorem atomReplay6939 : Numerics.SpanFeatureBounds (atomOwner ⟨6939,by decide⟩) (atomSpan ⟨6939,by decide⟩) (atomLeft ⟨6939,by decide⟩) (atomRight ⟨6939,by decide⟩) := by
  have hs : atomSpan ⟨6939,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6939,by decide⟩ = (⟨268763,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6939,by decide⟩ = (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6939_0_0j0
  · exact n6939_0_0j1
  · exact n6939_0_0j2
  · exact n6939_0_0j3
  · exact n6939_0_0j4
  · exact n6939_0_0j5
  · exact n6939_0_0j6
  · exact n6939_0_0j7
  · exact n6939_0_0j8
  · exact n6939_0_0j9
  · exact n6939_0_0j10
private theorem n6940_0_0j0 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t0
private theorem n6940_0_0j1 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t1
private theorem n6940_0_0j2 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t2
private theorem n6940_0_0j3 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t3
private theorem n6940_0_0j5 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t5
private theorem n6940_0_0j6 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6940_0_0v (fun _ => activeSpan131) n6940_0_0t6
private theorem n6940_0_0j7 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t7
private theorem n6940_0_0j8 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t8
private theorem n6940_0_0j9 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6940_0_0v (by simp) n6940_0_0t9
private theorem n6940_0_0j4 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6940_valid endpointValue6941_valid endpointPass6940_4
private theorem n6940_0_0j10 : SpanFeatureComponent (atomOwner ⟨6940,by decide⟩) 131 (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6940_valid endpointValue6941_valid endpointPass6940_10
theorem atomReplay6940 : Numerics.SpanFeatureBounds (atomOwner ⟨6940,by decide⟩) (atomSpan ⟨6940,by decide⟩) (atomLeft ⟨6940,by decide⟩) (atomRight ⟨6940,by decide⟩) := by
  have hs : atomSpan ⟨6940,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6940,by decide⟩ = (⟨29723418287,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6940,by decide⟩ = (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6940_0_0j0
  · exact n6940_0_0j1
  · exact n6940_0_0j2
  · exact n6940_0_0j3
  · exact n6940_0_0j4
  · exact n6940_0_0j5
  · exact n6940_0_0j6
  · exact n6940_0_0j7
  · exact n6940_0_0j8
  · exact n6940_0_0j9
  · exact n6940_0_0j10
private theorem n6941_0_0j0 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t0
private theorem n6941_0_0j1 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t1
private theorem n6941_0_0j2 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t2
private theorem n6941_0_0j3 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t3
private theorem n6941_0_0j5 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t5
private theorem n6941_0_0j6 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6941_0_0v (fun _ => activeSpan131) n6941_0_0t6
private theorem n6941_0_0j7 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t7
private theorem n6941_0_0j8 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t8
private theorem n6941_0_0j9 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6941_0_0v (by simp) n6941_0_0t9
private theorem n6941_0_0j4 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6941_valid endpointValue6942_valid endpointPass6941_4
private theorem n6941_0_0j10 : SpanFeatureComponent (atomOwner ⟨6941,by decide⟩) 131 (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6941_valid endpointValue6942_valid endpointPass6941_10
theorem atomReplay6941 : Numerics.SpanFeatureBounds (atomOwner ⟨6941,by decide⟩) (atomSpan ⟨6941,by decide⟩) (atomLeft ⟨6941,by decide⟩) (atomRight ⟨6941,by decide⟩) := by
  have hs : atomSpan ⟨6941,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6941,by decide⟩ = (⟨3715474967,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6941,by decide⟩ = (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6941_0_0j0
  · exact n6941_0_0j1
  · exact n6941_0_0j2
  · exact n6941_0_0j3
  · exact n6941_0_0j4
  · exact n6941_0_0j5
  · exact n6941_0_0j6
  · exact n6941_0_0j7
  · exact n6941_0_0j8
  · exact n6941_0_0j9
  · exact n6941_0_0j10
private theorem n6942_0_0j0 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t0
private theorem n6942_0_0j1 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t1
private theorem n6942_0_0j2 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t2
private theorem n6942_0_0j3 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t3
private theorem n6942_0_0j5 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t5
private theorem n6942_0_0j6 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6942_0_0v (fun _ => activeSpan131) n6942_0_0t6
private theorem n6942_0_0j7 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t7
private theorem n6942_0_0j8 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t8
private theorem n6942_0_0j9 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6942_0_0v (by simp) n6942_0_0t9
private theorem n6942_0_0j4 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6942_valid endpointValue6943_valid endpointPass6942_4
private theorem n6942_0_0j10 : SpanFeatureComponent (atomOwner ⟨6942,by decide⟩) 131 (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) (⟨464446331,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6942_valid endpointValue6943_valid endpointPass6942_10
theorem atomReplay6942 : Numerics.SpanFeatureBounds (atomOwner ⟨6942,by decide⟩) (atomSpan ⟨6942,by decide⟩) (atomLeft ⟨6942,by decide⟩) (atomRight ⟨6942,by decide⟩) := by
  have hs : atomSpan ⟨6942,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6942,by decide⟩ = (⟨1100895631,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6942,by decide⟩ = (⟨464446331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6942_0_0j0
  · exact n6942_0_0j1
  · exact n6942_0_0j2
  · exact n6942_0_0j3
  · exact n6942_0_0j4
  · exact n6942_0_0j5
  · exact n6942_0_0j6
  · exact n6942_0_0j7
  · exact n6942_0_0j8
  · exact n6942_0_0j9
  · exact n6942_0_0j10
private theorem n6943_0_0j0 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t0
private theorem n6943_0_0j1 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t1
private theorem n6943_0_0j2 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t2
private theorem n6943_0_0j3 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t3
private theorem n6943_0_0j5 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t5
private theorem n6943_0_0j6 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n6943_0_0v (fun _ => activeSpan131) n6943_0_0t6
private theorem n6943_0_0j7 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t7
private theorem n6943_0_0j8 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t8
private theorem n6943_0_0j9 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6943_0_0v (by simp) n6943_0_0t9
private theorem n6943_0_0j4 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6943_valid endpointValue6944_valid endpointPass6943_4
private theorem n6943_0_0j10 : SpanFeatureComponent (atomOwner ⟨6943,by decide⟩) 131 (⟨464446331,707788800,by decide,by decide⟩ : ℚ) (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6943_valid endpointValue6944_valid endpointPass6943_10
theorem atomReplay6943 : Numerics.SpanFeatureBounds (atomOwner ⟨6943,by decide⟩) (atomSpan ⟨6943,by decide⟩) (atomLeft ⟨6943,by decide⟩) (atomRight ⟨6943,by decide⟩) := by
  have hs : atomSpan ⟨6943,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨6943,by decide⟩ = (⟨464446331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6943,by decide⟩ = (⟨29724949171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6943_0_0j0
  · exact n6943_0_0j1
  · exact n6943_0_0j2
  · exact n6943_0_0j3
  · exact n6943_0_0j4
  · exact n6943_0_0j5
  · exact n6943_0_0j6
  · exact n6943_0_0j7
  · exact n6943_0_0j8
  · exact n6943_0_0j9
  · exact n6943_0_0j10

theorem replayPart216 : CoversIndices AtomReplayed 6912 6944 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6912 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6912
  · intro h
    exact atomReplay6913
  · intro h
    exact atomReplay6914
  · intro h
    exact atomReplay6915
  · intro h
    exact atomReplay6916
  · intro h
    exact atomReplay6917
  · intro h
    exact atomReplay6918
  · intro h
    exact atomReplay6919
  · intro h
    exact atomReplay6920
  · intro h
    exact atomReplay6921
  · intro h
    exact atomReplay6922
  · intro h
    exact atomReplay6923
  · intro h
    exact atomReplay6924
  · intro h
    exact atomReplay6925
  · intro h
    exact atomReplay6926
  · intro h
    exact atomReplay6927
  · intro h
    exact atomReplay6928
  · intro h
    exact atomReplay6929
  · intro h
    exact atomReplay6930
  · intro h
    exact atomReplay6931
  · intro h
    exact atomReplay6932
  · intro h
    exact atomReplay6933
  · intro h
    exact atomReplay6934
  · intro h
    exact atomReplay6935
  · intro h
    exact atomReplay6936
  · intro h
    exact atomReplay6937
  · intro h
    exact atomReplay6938
  · intro h
    exact atomReplay6939
  · intro h
    exact atomReplay6940
  · intro h
    exact atomReplay6941
  · intro h
    exact atomReplay6942
  · intro h
    exact atomReplay6943
end Frankl.CertificateFeature
