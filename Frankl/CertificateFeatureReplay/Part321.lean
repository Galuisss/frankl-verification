import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part321
import Frankl.CertificateFeatureReplay.Part319
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10272_0_0j0 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t0
private theorem n10272_0_0j1 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t1
private theorem n10272_0_0j2 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t2
private theorem n10272_0_0j3 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t3
private theorem n10272_0_0j5 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t5
private theorem n10272_0_0j6 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10272_0_0v (fun _ => activeSpan136) n10272_0_0t6
private theorem n10272_0_0j7 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t7
private theorem n10272_0_0j8 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t8
private theorem n10272_0_0j9 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10272_0_0v (by simp) n10272_0_0t9
private theorem n10272_0_0j4 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10272_valid endpointValue10273_valid endpointPass10272_4
private theorem n10272_0_0j10 : SpanFeatureComponent (atomOwner ⟨10272,by decide⟩) 136 (⟨17952503,26214400,by decide,by decide⟩ : ℚ) (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10272_valid endpointValue10273_valid endpointPass10272_10
theorem atomReplay10272 : Numerics.SpanFeatureBounds (atomOwner ⟨10272,by decide⟩) (atomSpan ⟨10272,by decide⟩) (atomLeft ⟨10272,by decide⟩) (atomRight ⟨10272,by decide⟩) := by
  have hs : atomSpan ⟨10272,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10272,by decide⟩ = (⟨17952503,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10272,by decide⟩ = (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10272_0_0j0
  · exact n10272_0_0j1
  · exact n10272_0_0j2
  · exact n10272_0_0j3
  · exact n10272_0_0j4
  · exact n10272_0_0j5
  · exact n10272_0_0j6
  · exact n10272_0_0j7
  · exact n10272_0_0j8
  · exact n10272_0_0j9
  · exact n10272_0_0j10
private theorem n10273_0_0j0 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t0
private theorem n10273_0_0j1 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t1
private theorem n10273_0_0j2 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t2
private theorem n10273_0_0j3 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t3
private theorem n10273_0_0j5 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t5
private theorem n10273_0_0j6 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10273_0_0v (fun _ => activeSpan136) n10273_0_0t6
private theorem n10273_0_0j7 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t7
private theorem n10273_0_0j8 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t8
private theorem n10273_0_0j9 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10273_0_0v (by simp) n10273_0_0t9
private theorem n10273_0_0j4 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10273_valid endpointValue10274_valid endpointPass10273_4
private theorem n10273_0_0j10 : SpanFeatureComponent (atomOwner ⟨10273,by decide⟩) 136 (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10273_valid endpointValue10274_valid endpointPass10273_10
theorem atomReplay10273 : Numerics.SpanFeatureBounds (atomOwner ⟨10273,by decide⟩) (atomSpan ⟨10273,by decide⟩) (atomLeft ⟨10273,by decide⟩) (atomRight ⟨10273,by decide⟩) := by
  have hs : atomSpan ⟨10273,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10273,by decide⟩ = (⟨31022096651,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10273,by decide⟩ = (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10273_0_0j0
  · exact n10273_0_0j1
  · exact n10273_0_0j2
  · exact n10273_0_0j3
  · exact n10273_0_0j4
  · exact n10273_0_0j5
  · exact n10273_0_0j6
  · exact n10273_0_0j7
  · exact n10273_0_0j8
  · exact n10273_0_0j9
  · exact n10273_0_0j10
private theorem n10274_0_0j0 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t0
private theorem n10274_0_0j1 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t1
private theorem n10274_0_0j2 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t2
private theorem n10274_0_0j3 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t3
private theorem n10274_0_0j5 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t5
private theorem n10274_0_0j6 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10274_0_0v (fun _ => activeSpan136) n10274_0_0t6
private theorem n10274_0_0j7 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t7
private theorem n10274_0_0j8 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t8
private theorem n10274_0_0j9 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10274_0_0v (by simp) n10274_0_0t9
private theorem n10274_0_0j4 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10274_valid endpointValue10275_valid endpointPass10274_4
private theorem n10274_0_0j10 : SpanFeatureComponent (atomOwner ⟨10274,by decide⟩) 136 (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10274_valid endpointValue10275_valid endpointPass10274_10
theorem atomReplay10274 : Numerics.SpanFeatureBounds (atomOwner ⟨10274,by decide⟩) (atomSpan ⟨10274,by decide⟩) (atomLeft ⟨10274,by decide⟩) (atomRight ⟨10274,by decide⟩) := by
  have hs : atomSpan ⟨10274,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10274,by decide⟩ = (⟨3877783289,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10274,by decide⟩ = (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10274_0_0j0
  · exact n10274_0_0j1
  · exact n10274_0_0j2
  · exact n10274_0_0j3
  · exact n10274_0_0j4
  · exact n10274_0_0j5
  · exact n10274_0_0j6
  · exact n10274_0_0j7
  · exact n10274_0_0j8
  · exact n10274_0_0j9
  · exact n10274_0_0j10
private theorem n10275_0_0j0 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t0
private theorem n10275_0_0j1 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t1
private theorem n10275_0_0j2 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t2
private theorem n10275_0_0j3 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t3
private theorem n10275_0_0j5 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t5
private theorem n10275_0_0j6 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10275_0_0v (fun _ => activeSpan136) n10275_0_0t6
private theorem n10275_0_0j7 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t7
private theorem n10275_0_0j8 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t8
private theorem n10275_0_0j9 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10275_0_0v (by simp) n10275_0_0t9
private theorem n10275_0_0j4 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10275_valid endpointValue10276_valid endpointPass10275_4
private theorem n10275_0_0j10 : SpanFeatureComponent (atomOwner ⟨10275,by decide⟩) 136 (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) (⟨7573877,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10275_valid endpointValue10276_valid endpointPass10275_10
theorem atomReplay10275 : Numerics.SpanFeatureBounds (atomOwner ⟨10275,by decide⟩) (atomSpan ⟨10275,by decide⟩) (atomLeft ⟨10275,by decide⟩) (atomRight ⟨10275,by decide⟩) := by
  have hs : atomSpan ⟨10275,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10275,by decide⟩ = (⟨1148979043,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10275,by decide⟩ = (⟨7573877,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10275_0_0j0
  · exact n10275_0_0j1
  · exact n10275_0_0j2
  · exact n10275_0_0j3
  · exact n10275_0_0j4
  · exact n10275_0_0j5
  · exact n10275_0_0j6
  · exact n10275_0_0j7
  · exact n10275_0_0j8
  · exact n10275_0_0j9
  · exact n10275_0_0j10
private theorem n10276_0_0j0 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t0
private theorem n10276_0_0j1 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t1
private theorem n10276_0_0j2 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t2
private theorem n10276_0_0j3 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t3
private theorem n10276_0_0j5 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t5
private theorem n10276_0_0j6 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10276_0_0v (fun _ => activeSpan136) n10276_0_0t6
private theorem n10276_0_0j7 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t7
private theorem n10276_0_0j8 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t8
private theorem n10276_0_0j9 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10276_0_0v (by simp) n10276_0_0t9
private theorem n10276_0_0j4 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10276_valid endpointValue10277_valid endpointPass10276_4
private theorem n10276_0_0j10 : SpanFeatureComponent (atomOwner ⟨10276,by decide⟩) 136 (⟨7573877,11059200,by decide,by decide⟩ : ℚ) (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10276_valid endpointValue10277_valid endpointPass10276_10
theorem atomReplay10276 : Numerics.SpanFeatureBounds (atomOwner ⟨10276,by decide⟩) (atomSpan ⟨10276,by decide⟩) (atomLeft ⟨10276,by decide⟩) (atomRight ⟨10276,by decide⟩) := by
  have hs : atomSpan ⟨10276,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10276,by decide⟩ = (⟨7573877,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10276,by decide⟩ = (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10276_0_0j0
  · exact n10276_0_0j1
  · exact n10276_0_0j2
  · exact n10276_0_0j3
  · exact n10276_0_0j4
  · exact n10276_0_0j5
  · exact n10276_0_0j6
  · exact n10276_0_0j7
  · exact n10276_0_0j8
  · exact n10276_0_0j9
  · exact n10276_0_0j10
private theorem n10277_0_0j0 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t0
private theorem n10277_0_0j1 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t1
private theorem n10277_0_0j2 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t2
private theorem n10277_0_0j3 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t3
private theorem n10277_0_0j5 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t5
private theorem n10277_0_0j6 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10277_0_0v (fun _ => activeSpan136) n10277_0_0t6
private theorem n10277_0_0j7 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t7
private theorem n10277_0_0j8 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t8
private theorem n10277_0_0j9 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10277_0_0v (by simp) n10277_0_0t9
private theorem n10277_0_0j4 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10277_valid endpointValue10278_valid endpointPass10277_4
private theorem n10277_0_0j10 : SpanFeatureComponent (atomOwner ⟨10277,by decide⟩) 136 (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) (⟨143624661,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10277_valid endpointValue10278_valid endpointPass10277_10
theorem atomReplay10277 : Numerics.SpanFeatureBounds (atomOwner ⟨10277,by decide⟩) (atomSpan ⟨10277,by decide⟩) (atomLeft ⟨10277,by decide⟩) (atomRight ⟨10277,by decide⟩) := by
  have hs : atomSpan ⟨10277,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10277,by decide⟩ = (⟨31022764399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10277,by decide⟩ = (⟨143624661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10277_0_0j0
  · exact n10277_0_0j1
  · exact n10277_0_0j2
  · exact n10277_0_0j3
  · exact n10277_0_0j4
  · exact n10277_0_0j5
  · exact n10277_0_0j6
  · exact n10277_0_0j7
  · exact n10277_0_0j8
  · exact n10277_0_0j9
  · exact n10277_0_0j10
private theorem n10278_0_0j0 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t0
private theorem n10278_0_0j1 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t1
private theorem n10278_0_0j2 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t2
private theorem n10278_0_0j3 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t3
private theorem n10278_0_0j5 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t5
private theorem n10278_0_0j6 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10278_0_0v (fun _ => activeSpan136) n10278_0_0t6
private theorem n10278_0_0j7 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t7
private theorem n10278_0_0j8 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t8
private theorem n10278_0_0j9 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10278_0_0v (by simp) n10278_0_0t9
private theorem n10278_0_0j4 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10278_valid endpointValue10279_valid endpointPass10278_4
private theorem n10278_0_0j10 : SpanFeatureComponent (atomOwner ⟨10278,by decide⟩) 136 (⟨143624661,209715200,by decide,by decide⟩ : ℚ) (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10278_valid endpointValue10279_valid endpointPass10278_10
theorem atomReplay10278 : Numerics.SpanFeatureBounds (atomOwner ⟨10278,by decide⟩) (atomSpan ⟨10278,by decide⟩) (atomLeft ⟨10278,by decide⟩) (atomRight ⟨10278,by decide⟩) := by
  have hs : atomSpan ⟨10278,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10278,by decide⟩ = (⟨143624661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10278,by decide⟩ = (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10278_0_0j0
  · exact n10278_0_0j1
  · exact n10278_0_0j2
  · exact n10278_0_0j3
  · exact n10278_0_0j4
  · exact n10278_0_0j5
  · exact n10278_0_0j6
  · exact n10278_0_0j7
  · exact n10278_0_0j8
  · exact n10278_0_0j9
  · exact n10278_0_0j10
private theorem n10279_0_0j0 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t0
private theorem n10279_0_0j1 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t1
private theorem n10279_0_0j2 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t2
private theorem n10279_0_0j3 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t3
private theorem n10279_0_0j5 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t5
private theorem n10279_0_0j6 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10279_0_0v (fun _ => activeSpan136) n10279_0_0t6
private theorem n10279_0_0j7 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t7
private theorem n10279_0_0j8 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t8
private theorem n10279_0_0j9 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10279_0_0v (by simp) n10279_0_0t9
private theorem n10279_0_0j4 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10279_valid endpointValue10280_valid endpointPass10279_4
private theorem n10279_0_0j10 : SpanFeatureComponent (atomOwner ⟨10279,by decide⟩) 136 (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) (⟨484738219,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10279_valid endpointValue10280_valid endpointPass10279_10
theorem atomReplay10279 : Numerics.SpanFeatureBounds (atomOwner ⟨10279,by decide⟩) (atomSpan ⟨10279,by decide⟩) (atomLeft ⟨10279,by decide⟩) (atomRight ⟨10279,by decide⟩) := by
  have hs : atomSpan ⟨10279,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10279,by decide⟩ = (⟨31023087317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10279,by decide⟩ = (⟨484738219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10279_0_0j0
  · exact n10279_0_0j1
  · exact n10279_0_0j2
  · exact n10279_0_0j3
  · exact n10279_0_0j4
  · exact n10279_0_0j5
  · exact n10279_0_0j6
  · exact n10279_0_0j7
  · exact n10279_0_0j8
  · exact n10279_0_0j9
  · exact n10279_0_0j10
private theorem n10280_0_0j0 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t0
private theorem n10280_0_0j1 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t1
private theorem n10280_0_0j2 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t2
private theorem n10280_0_0j3 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t3
private theorem n10280_0_0j5 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t5
private theorem n10280_0_0j6 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10280_0_0v (fun _ => activeSpan136) n10280_0_0t6
private theorem n10280_0_0j7 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t7
private theorem n10280_0_0j8 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t8
private theorem n10280_0_0j9 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10280_0_0v (by simp) n10280_0_0t9
private theorem n10280_0_0j4 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10280_valid endpointValue10281_valid endpointPass10280_4
private theorem n10280_0_0j10 : SpanFeatureComponent (atomOwner ⟨10280,by decide⟩) 136 (⟨484738219,707788800,by decide,by decide⟩ : ℚ) (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10280_valid endpointValue10281_valid endpointPass10280_10
theorem atomReplay10280 : Numerics.SpanFeatureBounds (atomOwner ⟨10280,by decide⟩) (atomSpan ⟨10280,by decide⟩) (atomLeft ⟨10280,by decide⟩) (atomRight ⟨10280,by decide⟩) := by
  have hs : atomSpan ⟨10280,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10280,by decide⟩ = (⟨484738219,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10280,by decide⟩ = (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10280_0_0j0
  · exact n10280_0_0j1
  · exact n10280_0_0j2
  · exact n10280_0_0j3
  · exact n10280_0_0j4
  · exact n10280_0_0j5
  · exact n10280_0_0j6
  · exact n10280_0_0j7
  · exact n10280_0_0j8
  · exact n10280_0_0j9
  · exact n10280_0_0j10
private theorem n10281_0_0j0 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t0
private theorem n10281_0_0j1 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t1
private theorem n10281_0_0j2 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t2
private theorem n10281_0_0j3 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t3
private theorem n10281_0_0j5 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t5
private theorem n10281_0_0j6 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10281_0_0v (fun _ => activeSpan136) n10281_0_0t6
private theorem n10281_0_0j7 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t7
private theorem n10281_0_0j8 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t8
private theorem n10281_0_0j9 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10281_0_0v (by simp) n10281_0_0t9
private theorem n10281_0_0j4 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10281_valid endpointValue10282_valid endpointPass10281_4
private theorem n10281_0_0j10 : SpanFeatureComponent (atomOwner ⟨10281,by decide⟩) 136 (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10281_valid endpointValue10282_valid endpointPass10281_10
theorem atomReplay10281 : Numerics.SpanFeatureBounds (atomOwner ⟨10281,by decide⟩) (atomSpan ⟨10281,by decide⟩) (atomLeft ⟨10281,by decide⟩) (atomRight ⟨10281,by decide⟩) := by
  have hs : atomSpan ⟨10281,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10281,by decide⟩ = (⟨1149014921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10281,by decide⟩ = (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10281_0_0j0
  · exact n10281_0_0j1
  · exact n10281_0_0j2
  · exact n10281_0_0j3
  · exact n10281_0_0j4
  · exact n10281_0_0j5
  · exact n10281_0_0j6
  · exact n10281_0_0j7
  · exact n10281_0_0j8
  · exact n10281_0_0j9
  · exact n10281_0_0j10
private theorem n10282_0_0j0 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t0
private theorem n10282_0_0j1 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t1
private theorem n10282_0_0j2 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t2
private theorem n10282_0_0j3 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t3
private theorem n10282_0_0j5 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t5
private theorem n10282_0_0j6 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10282_0_0v (fun _ => activeSpan136) n10282_0_0t6
private theorem n10282_0_0j7 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t7
private theorem n10282_0_0j8 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t8
private theorem n10282_0_0j9 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10282_0_0v (by simp) n10282_0_0t9
private theorem n10282_0_0j4 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10282_valid endpointValue10283_valid endpointPass10282_4
private theorem n10282_0_0j10 : SpanFeatureComponent (atomOwner ⟨10282,by decide⟩) 136 (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10282_valid endpointValue10283_valid endpointPass10282_10
theorem atomReplay10282 : Numerics.SpanFeatureBounds (atomOwner ⟨10282,by decide⟩) (atomSpan ⟨10282,by decide⟩) (atomLeft ⟨10282,by decide⟩) (atomRight ⟨10282,by decide⟩) := by
  have hs : atomSpan ⟨10282,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10282,by decide⟩ = (⟨3877944733,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10282,by decide⟩ = (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10282_0_0j0
  · exact n10282_0_0j1
  · exact n10282_0_0j2
  · exact n10282_0_0j3
  · exact n10282_0_0j4
  · exact n10282_0_0j5
  · exact n10282_0_0j6
  · exact n10282_0_0j7
  · exact n10282_0_0j8
  · exact n10282_0_0j9
  · exact n10282_0_0j10
private theorem n10283_0_0j0 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t0
private theorem n10283_0_0j1 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t1
private theorem n10283_0_0j2 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t2
private theorem n10283_0_0j3 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t3
private theorem n10283_0_0j5 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t5
private theorem n10283_0_0j6 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10283_0_0v (fun _ => activeSpan136) n10283_0_0t6
private theorem n10283_0_0j7 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t7
private theorem n10283_0_0j8 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t8
private theorem n10283_0_0j9 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10283_0_0v (by simp) n10283_0_0t9
private theorem n10283_0_0j4 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10283_valid endpointValue10284_valid endpointPass10283_4
private theorem n10283_0_0j10 : SpanFeatureComponent (atomOwner ⟨10283,by decide⟩) 136 (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) (⟨2244203,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10283_valid endpointValue10284_valid endpointPass10283_10
theorem atomReplay10283 : Numerics.SpanFeatureBounds (atomOwner ⟨10283,by decide⟩) (atomSpan ⟨10283,by decide⟩) (atomLeft ⟨10283,by decide⟩) (atomRight ⟨10283,by decide⟩) := by
  have hs : atomSpan ⟨10283,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10283,by decide⟩ = (⟨31023711001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10283,by decide⟩ = (⟨2244203,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10283_0_0j0
  · exact n10283_0_0j1
  · exact n10283_0_0j2
  · exact n10283_0_0j3
  · exact n10283_0_0j4
  · exact n10283_0_0j5
  · exact n10283_0_0j6
  · exact n10283_0_0j7
  · exact n10283_0_0j8
  · exact n10283_0_0j9
  · exact n10283_0_0j10
private theorem n10284_0_0j0 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t0
private theorem n10284_0_0j1 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t1
private theorem n10284_0_0j2 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t2
private theorem n10284_0_0j3 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t3
private theorem n10284_0_0j5 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t5
private theorem n10284_0_0j6 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10284_0_0v (fun _ => activeSpan136) n10284_0_0t6
private theorem n10284_0_0j7 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t7
private theorem n10284_0_0j8 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t8
private theorem n10284_0_0j9 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10284_0_0v (by simp) n10284_0_0t9
private theorem n10284_0_0j4 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10284_valid endpointValue10285_valid endpointPass10284_4
private theorem n10284_0_0j10 : SpanFeatureComponent (atomOwner ⟨10284,by decide⟩) 136 (⟨2244203,3276800,by decide,by decide⟩ : ℚ) (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10284_valid endpointValue10285_valid endpointPass10284_10
theorem atomReplay10284 : Numerics.SpanFeatureBounds (atomOwner ⟨10284,by decide⟩) (atomSpan ⟨10284,by decide⟩) (atomLeft ⟨10284,by decide⟩) (atomRight ⟨10284,by decide⟩) := by
  have hs : atomSpan ⟨10284,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10284,by decide⟩ = (⟨2244203,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10284,by decide⟩ = (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10284_0_0j0
  · exact n10284_0_0j1
  · exact n10284_0_0j2
  · exact n10284_0_0j3
  · exact n10284_0_0j4
  · exact n10284_0_0j5
  · exact n10284_0_0j6
  · exact n10284_0_0j7
  · exact n10284_0_0j8
  · exact n10284_0_0j9
  · exact n10284_0_0j10
private theorem n10285_0_0j0 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t0
private theorem n10285_0_0j1 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t1
private theorem n10285_0_0j2 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t2
private theorem n10285_0_0j3 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t3
private theorem n10285_0_0j5 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t5
private theorem n10285_0_0j6 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10285_0_0v (fun _ => activeSpan136) n10285_0_0t6
private theorem n10285_0_0j7 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t7
private theorem n10285_0_0j8 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t8
private theorem n10285_0_0j9 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10285_0_0v (by simp) n10285_0_0t9
private theorem n10285_0_0j4 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10285_valid endpointValue10286_valid endpointPass10285_4
private theorem n10285_0_0j10 : SpanFeatureComponent (atomOwner ⟨10285,by decide⟩) 136 (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) (⟨484757009,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10285_valid endpointValue10286_valid endpointPass10285_10
theorem atomReplay10285 : Numerics.SpanFeatureBounds (atomOwner ⟨10285,by decide⟩) (atomSpan ⟨10285,by decide⟩) (atomLeft ⟨10285,by decide⟩) (atomRight ⟨10285,by decide⟩) := by
  have hs : atomSpan ⟨10285,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10285,by decide⟩ = (⟨3878019899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10285,by decide⟩ = (⟨484757009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10285_0_0j0
  · exact n10285_0_0j1
  · exact n10285_0_0j2
  · exact n10285_0_0j3
  · exact n10285_0_0j4
  · exact n10285_0_0j5
  · exact n10285_0_0j6
  · exact n10285_0_0j7
  · exact n10285_0_0j8
  · exact n10285_0_0j9
  · exact n10285_0_0j10
private theorem n10286_0_0j0 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t0
private theorem n10286_0_0j1 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t1
private theorem n10286_0_0j2 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t2
private theorem n10286_0_0j3 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t3
private theorem n10286_0_0j5 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t5
private theorem n10286_0_0j6 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10286_0_0v (fun _ => activeSpan136) n10286_0_0t6
private theorem n10286_0_0j7 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t7
private theorem n10286_0_0j8 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t8
private theorem n10286_0_0j9 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10286_0_0v (by simp) n10286_0_0t9
private theorem n10286_0_0j4 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10286_valid endpointValue10287_valid endpointPass10286_4
private theorem n10286_0_0j10 : SpanFeatureComponent (atomOwner ⟨10286,by decide⟩) 136 (⟨484757009,707788800,by decide,by decide⟩ : ℚ) (⟨143633011,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10286_valid endpointValue10287_valid endpointPass10286_10
theorem atomReplay10286 : Numerics.SpanFeatureBounds (atomOwner ⟨10286,by decide⟩) (atomSpan ⟨10286,by decide⟩) (atomLeft ⟨10286,by decide⟩) (atomRight ⟨10286,by decide⟩) := by
  have hs : atomSpan ⟨10286,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10286,by decide⟩ = (⟨484757009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10286,by decide⟩ = (⟨143633011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10286_0_0j0
  · exact n10286_0_0j1
  · exact n10286_0_0j2
  · exact n10286_0_0j3
  · exact n10286_0_0j4
  · exact n10286_0_0j5
  · exact n10286_0_0j6
  · exact n10286_0_0j7
  · exact n10286_0_0j8
  · exact n10286_0_0j9
  · exact n10286_0_0j10
private theorem n10287_0_0j0 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t0
private theorem n10287_0_0j1 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t1
private theorem n10287_0_0j2 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t2
private theorem n10287_0_0j3 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t3
private theorem n10287_0_0j5 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t5
private theorem n10287_0_0j6 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10287_0_0v (fun _ => activeSpan136) n10287_0_0t6
private theorem n10287_0_0j7 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t7
private theorem n10287_0_0j8 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t8
private theorem n10287_0_0j9 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10287_0_0v (by simp) n10287_0_0t9
private theorem n10287_0_0j4 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10287_valid endpointValue10288_valid endpointPass10287_4
private theorem n10287_0_0j10 : SpanFeatureComponent (atomOwner ⟨10287,by decide⟩) 136 (⟨143633011,209715200,by decide,by decide⟩ : ℚ) (⟨118351,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10287_valid endpointValue10288_valid endpointPass10287_10
theorem atomReplay10287 : Numerics.SpanFeatureBounds (atomOwner ⟨10287,by decide⟩) (atomSpan ⟨10287,by decide⟩) (atomLeft ⟨10287,by decide⟩) (atomRight ⟨10287,by decide⟩) := by
  have hs : atomSpan ⟨10287,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10287,by decide⟩ = (⟨143633011,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10287,by decide⟩ = (⟨118351,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10287_0_0j0
  · exact n10287_0_0j1
  · exact n10287_0_0j2
  · exact n10287_0_0j3
  · exact n10287_0_0j4
  · exact n10287_0_0j5
  · exact n10287_0_0j6
  · exact n10287_0_0j7
  · exact n10287_0_0j8
  · exact n10287_0_0j9
  · exact n10287_0_0j10
private theorem n10288_0_0j0 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t0
private theorem n10288_0_0j1 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t1
private theorem n10288_0_0j2 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t2
private theorem n10288_0_0j3 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t3
private theorem n10288_0_0j5 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t5
private theorem n10288_0_0j6 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10288_0_0v (fun _ => activeSpan136) n10288_0_0t6
private theorem n10288_0_0j7 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t7
private theorem n10288_0_0j8 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t8
private theorem n10288_0_0j9 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10288_0_0v (by simp) n10288_0_0t9
private theorem n10288_0_0j4 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10288_valid endpointValue10289_valid endpointPass10288_4
private theorem n10288_0_0j10 : SpanFeatureComponent (atomOwner ⟨10288,by decide⟩) 136 (⟨118351,172800,by decide,by decide⟩ : ℚ) (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10288_valid endpointValue10289_valid endpointPass10288_10
theorem atomReplay10288 : Numerics.SpanFeatureBounds (atomOwner ⟨10288,by decide⟩) (atomSpan ⟨10288,by decide⟩) (atomLeft ⟨10288,by decide⟩) (atomRight ⟨10288,by decide⟩) := by
  have hs : atomSpan ⟨10288,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10288,by decide⟩ = (⟨118351,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10288,by decide⟩ = (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10288_0_0j0
  · exact n10288_0_0j1
  · exact n10288_0_0j2
  · exact n10288_0_0j3
  · exact n10288_0_0j4
  · exact n10288_0_0j5
  · exact n10288_0_0j6
  · exact n10288_0_0j7
  · exact n10288_0_0j8
  · exact n10288_0_0j9
  · exact n10288_0_0j10
private theorem n10289_0_0j0 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t0
private theorem n10289_0_0j1 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t1
private theorem n10289_0_0j2 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t2
private theorem n10289_0_0j3 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t3
private theorem n10289_0_0j5 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t5
private theorem n10289_0_0j6 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10289_0_0v (fun _ => activeSpan136) n10289_0_0t6
private theorem n10289_0_0j7 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t7
private theorem n10289_0_0j8 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t8
private theorem n10289_0_0j9 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10289_0_0v (by simp) n10289_0_0t9
private theorem n10289_0_0j4 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10289_valid endpointValue10290_valid endpointPass10289_4
private theorem n10289_0_0j10 : SpanFeatureComponent (atomOwner ⟨10289,by decide⟩) 136 (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) (⟨17954589,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10289_valid endpointValue10290_valid endpointPass10289_10
theorem atomReplay10289 : Numerics.SpanFeatureBounds (atomOwner ⟨10289,by decide⟩) (atomSpan ⟨10289,by decide⟩) (atomLeft ⟨10289,by decide⟩) (atomRight ⟨10289,by decide⟩) := by
  have hs : atomSpan ⟨10289,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10289,by decide⟩ = (⟨3878158879,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10289,by decide⟩ = (⟨17954589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10289_0_0j0
  · exact n10289_0_0j1
  · exact n10289_0_0j2
  · exact n10289_0_0j3
  · exact n10289_0_0j4
  · exact n10289_0_0j5
  · exact n10289_0_0j6
  · exact n10289_0_0j7
  · exact n10289_0_0j8
  · exact n10289_0_0j9
  · exact n10289_0_0j10
private theorem n10290_0_0j0 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t0
private theorem n10290_0_0j1 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t1
private theorem n10290_0_0j2 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t2
private theorem n10290_0_0j3 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t3
private theorem n10290_0_0j5 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t5
private theorem n10290_0_0j6 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10290_0_0v (fun _ => activeSpan136) n10290_0_0t6
private theorem n10290_0_0j7 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t7
private theorem n10290_0_0j8 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t8
private theorem n10290_0_0j9 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10290_0_0v (by simp) n10290_0_0t9
private theorem n10290_0_0j4 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10290_valid endpointValue10291_valid endpointPass10290_4
private theorem n10290_0_0j10 : SpanFeatureComponent (atomOwner ⟨10290,by decide⟩) 136 (⟨17954589,26214400,by decide,by decide⟩ : ℚ) (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10290_valid endpointValue10291_valid endpointPass10290_10
theorem atomReplay10290 : Numerics.SpanFeatureBounds (atomOwner ⟨10290,by decide⟩) (atomSpan ⟨10290,by decide⟩) (atomLeft ⟨10290,by decide⟩) (atomRight ⟨10290,by decide⟩) := by
  have hs : atomSpan ⟨10290,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10290,by decide⟩ = (⟨17954589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10290,by decide⟩ = (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10290_0_0j0
  · exact n10290_0_0j1
  · exact n10290_0_0j2
  · exact n10290_0_0j3
  · exact n10290_0_0j4
  · exact n10290_0_0j5
  · exact n10290_0_0j6
  · exact n10290_0_0j7
  · exact n10290_0_0j8
  · exact n10290_0_0j9
  · exact n10290_0_0j10
private theorem n10291_0_0j0 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t0
private theorem n10291_0_0j1 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t1
private theorem n10291_0_0j2 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t2
private theorem n10291_0_0j3 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t3
private theorem n10291_0_0j5 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t5
private theorem n10291_0_0j6 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10291_0_0v (fun _ => activeSpan136) n10291_0_0t6
private theorem n10291_0_0j7 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t7
private theorem n10291_0_0j8 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t8
private theorem n10291_0_0j9 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10291_0_0v (by simp) n10291_0_0t9
private theorem n10291_0_0j4 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10291_valid endpointValue10292_valid endpointPass10291_4
private theorem n10291_0_0j10 : SpanFeatureComponent (atomOwner ⟨10291,by decide⟩) 136 (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) (⟨60597703,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10291_valid endpointValue10292_valid endpointPass10291_10
theorem atomReplay10291 : Numerics.SpanFeatureBounds (atomOwner ⟨10291,by decide⟩) (atomSpan ⟨10291,by decide⟩) (atomLeft ⟨10291,by decide⟩) (atomRight ⟨10291,by decide⟩) := by
  have hs : atomSpan ⟨10291,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10291,by decide⟩ = (⟨3878222597,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10291,by decide⟩ = (⟨60597703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10291_0_0j0
  · exact n10291_0_0j1
  · exact n10291_0_0j2
  · exact n10291_0_0j3
  · exact n10291_0_0j4
  · exact n10291_0_0j5
  · exact n10291_0_0j6
  · exact n10291_0_0j7
  · exact n10291_0_0j8
  · exact n10291_0_0j9
  · exact n10291_0_0j10
private theorem n10292_0_0j0 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t0
private theorem n10292_0_0j1 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t1
private theorem n10292_0_0j2 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t2
private theorem n10292_0_0j3 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t3
private theorem n10292_0_0j5 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t5
private theorem n10292_0_0j6 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10292_0_0v (fun _ => activeSpan136) n10292_0_0t6
private theorem n10292_0_0j7 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t7
private theorem n10292_0_0j8 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t8
private theorem n10292_0_0j9 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10292_0_0v (by simp) n10292_0_0t9
private theorem n10292_0_0j4 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10292_valid endpointValue10293_valid endpointPass10292_4
private theorem n10292_0_0j10 : SpanFeatureComponent (atomOwner ⟨10292,by decide⟩) 136 (⟨60597703,88473600,by decide,by decide⟩ : ℚ) (⟨143640089,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10292_valid endpointValue10293_valid endpointPass10292_10
theorem atomReplay10292 : Numerics.SpanFeatureBounds (atomOwner ⟨10292,by decide⟩) (atomSpan ⟨10292,by decide⟩) (atomLeft ⟨10292,by decide⟩) (atomRight ⟨10292,by decide⟩) := by
  have hs : atomSpan ⟨10292,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10292,by decide⟩ = (⟨60597703,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10292,by decide⟩ = (⟨143640089,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10292_0_0j0
  · exact n10292_0_0j1
  · exact n10292_0_0j2
  · exact n10292_0_0j3
  · exact n10292_0_0j4
  · exact n10292_0_0j5
  · exact n10292_0_0j6
  · exact n10292_0_0j7
  · exact n10292_0_0j8
  · exact n10292_0_0j9
  · exact n10292_0_0j10
private theorem n10293_0_0j0 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t0
private theorem n10293_0_0j1 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t1
private theorem n10293_0_0j2 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t2
private theorem n10293_0_0j3 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t3
private theorem n10293_0_0j5 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t5
private theorem n10293_0_0j6 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10293_0_0v (fun _ => activeSpan136) n10293_0_0t6
private theorem n10293_0_0j7 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t7
private theorem n10293_0_0j8 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t8
private theorem n10293_0_0j9 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10293_0_0v (by simp) n10293_0_0t9
private theorem n10293_0_0j4 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10293_valid endpointValue10294_valid endpointPass10293_4
private theorem n10293_0_0j10 : SpanFeatureComponent (atomOwner ⟨10293,by decide⟩) 136 (⟨143640089,209715200,by decide,by decide⟩ : ℚ) (⟨484788853,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10293_valid endpointValue10294_valid endpointPass10293_10
theorem atomReplay10293 : Numerics.SpanFeatureBounds (atomOwner ⟨10293,by decide⟩) (atomSpan ⟨10293,by decide⟩) (atomLeft ⟨10293,by decide⟩) (atomRight ⟨10293,by decide⟩) := by
  have hs : atomSpan ⟨10293,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10293,by decide⟩ = (⟨143640089,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10293,by decide⟩ = (⟨484788853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10293_0_0j0
  · exact n10293_0_0j1
  · exact n10293_0_0j2
  · exact n10293_0_0j3
  · exact n10293_0_0j4
  · exact n10293_0_0j5
  · exact n10293_0_0j6
  · exact n10293_0_0j7
  · exact n10293_0_0j8
  · exact n10293_0_0j9
  · exact n10293_0_0j10
private theorem n10294_0_0j0 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t0
private theorem n10294_0_0j1 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t1
private theorem n10294_0_0j2 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t2
private theorem n10294_0_0j3 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t3
private theorem n10294_0_0j5 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t5
private theorem n10294_0_0j6 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10294_0_0v (fun _ => activeSpan136) n10294_0_0t6
private theorem n10294_0_0j7 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t7
private theorem n10294_0_0j8 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t8
private theorem n10294_0_0j9 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10294_0_0v (by simp) n10294_0_0t9
private theorem n10294_0_0j4 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10294_valid endpointValue10295_valid endpointPass10294_4
private theorem n10294_0_0j10 : SpanFeatureComponent (atomOwner ⟨10294,by decide⟩) 136 (⟨484788853,707788800,by decide,by decide⟩ : ℚ) (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10294_valid endpointValue10295_valid endpointPass10294_10
theorem atomReplay10294 : Numerics.SpanFeatureBounds (atomOwner ⟨10294,by decide⟩) (atomSpan ⟨10294,by decide⟩) (atomLeft ⟨10294,by decide⟩) (atomRight ⟨10294,by decide⟩) := by
  have hs : atomSpan ⟨10294,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10294,by decide⟩ = (⟨484788853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10294,by decide⟩ = (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10294_0_0j0
  · exact n10294_0_0j1
  · exact n10294_0_0j2
  · exact n10294_0_0j3
  · exact n10294_0_0j4
  · exact n10294_0_0j5
  · exact n10294_0_0j6
  · exact n10294_0_0j7
  · exact n10294_0_0j8
  · exact n10294_0_0j9
  · exact n10294_0_0j10
private theorem n10295_0_0j0 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t0
private theorem n10295_0_0j1 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t1
private theorem n10295_0_0j2 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t2
private theorem n10295_0_0j3 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t3
private theorem n10295_0_0j5 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t5
private theorem n10295_0_0j6 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10295_0_0v (fun _ => activeSpan136) n10295_0_0t6
private theorem n10295_0_0j7 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t7
private theorem n10295_0_0j8 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t8
private theorem n10295_0_0j9 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10295_0_0v (by simp) n10295_0_0t9
private theorem n10295_0_0j4 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10295_valid endpointValue10296_valid endpointPass10295_4
private theorem n10295_0_0j10 : SpanFeatureComponent (atomOwner ⟨10295,by decide⟩) 136 (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) (⟨280553,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10295_valid endpointValue10296_valid endpointPass10295_10
theorem atomReplay10295 : Numerics.SpanFeatureBounds (atomOwner ⟨10295,by decide⟩) (atomSpan ⟨10295,by decide⟩) (atomLeft ⟨10295,by decide⟩) (atomRight ⟨10295,by decide⟩) := by
  have hs : atomSpan ⟨10295,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10295,by decide⟩ = (⟨3878338249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10295,by decide⟩ = (⟨280553,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10295_0_0j0
  · exact n10295_0_0j1
  · exact n10295_0_0j2
  · exact n10295_0_0j3
  · exact n10295_0_0j4
  · exact n10295_0_0j5
  · exact n10295_0_0j6
  · exact n10295_0_0j7
  · exact n10295_0_0j8
  · exact n10295_0_0j9
  · exact n10295_0_0j10
private theorem n10296_0_0j0 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t0
private theorem n10296_0_0j1 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t1
private theorem n10296_0_0j2 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t2
private theorem n10296_0_0j3 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t3
private theorem n10296_0_0j5 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t5
private theorem n10296_0_0j6 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10296_0_0v (fun _ => activeSpan136) n10296_0_0t6
private theorem n10296_0_0j7 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t7
private theorem n10296_0_0j8 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t8
private theorem n10296_0_0j9 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10296_0_0v (by simp) n10296_0_0t9
private theorem n10296_0_0j4 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10296_valid endpointValue10297_valid endpointPass10296_4
private theorem n10296_0_0j10 : SpanFeatureComponent (atomOwner ⟨10296,by decide⟩) 136 (⟨280553,409600,by decide,by decide⟩ : ℚ) (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10296_valid endpointValue10297_valid endpointPass10296_10
theorem atomReplay10296 : Numerics.SpanFeatureBounds (atomOwner ⟨10296,by decide⟩) (atomSpan ⟨10296,by decide⟩) (atomLeft ⟨10296,by decide⟩) (atomRight ⟨10296,by decide⟩) := by
  have hs : atomSpan ⟨10296,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10296,by decide⟩ = (⟨280553,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10296,by decide⟩ = (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10296_0_0j0
  · exact n10296_0_0j1
  · exact n10296_0_0j2
  · exact n10296_0_0j3
  · exact n10296_0_0j4
  · exact n10296_0_0j5
  · exact n10296_0_0j6
  · exact n10296_0_0j7
  · exact n10296_0_0j8
  · exact n10296_0_0j9
  · exact n10296_0_0j10
private theorem n10297_0_0j0 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t0
private theorem n10297_0_0j1 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t1
private theorem n10297_0_0j2 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t2
private theorem n10297_0_0j3 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t3
private theorem n10297_0_0j5 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t5
private theorem n10297_0_0j6 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10297_0_0v (fun _ => activeSpan136) n10297_0_0t6
private theorem n10297_0_0j7 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t7
private theorem n10297_0_0j8 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t8
private theorem n10297_0_0j9 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10297_0_0v (by simp) n10297_0_0t9
private theorem n10297_0_0j4 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10297_valid endpointValue10298_valid endpointPass10297_4
private theorem n10297_0_0j10 : SpanFeatureComponent (atomOwner ⟨10297,by decide⟩) 136 (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) (⟨484801811,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10297_valid endpointValue10298_valid endpointPass10297_10
theorem atomReplay10297 : Numerics.SpanFeatureBounds (atomOwner ⟨10297,by decide⟩) (atomSpan ⟨10297,by decide⟩) (atomLeft ⟨10297,by decide⟩) (atomRight ⟨10297,by decide⟩) := by
  have hs : atomSpan ⟨10297,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10297,by decide⟩ = (⟨3878390087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10297,by decide⟩ = (⟨484801811,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10297_0_0j0
  · exact n10297_0_0j1
  · exact n10297_0_0j2
  · exact n10297_0_0j3
  · exact n10297_0_0j4
  · exact n10297_0_0j5
  · exact n10297_0_0j6
  · exact n10297_0_0j7
  · exact n10297_0_0j8
  · exact n10297_0_0j9
  · exact n10297_0_0j10
private theorem n10298_0_0j0 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t0
private theorem n10298_0_0j1 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t1
private theorem n10298_0_0j2 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t2
private theorem n10298_0_0j3 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t3
private theorem n10298_0_0j5 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t5
private theorem n10298_0_0j6 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10298_0_0v (fun _ => activeSpan136) n10298_0_0t6
private theorem n10298_0_0j7 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t7
private theorem n10298_0_0j8 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t8
private theorem n10298_0_0j9 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10298_0_0v (by simp) n10298_0_0t9
private theorem n10298_0_0j4 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10298_valid endpointValue10299_valid endpointPass10298_4
private theorem n10298_0_0j10 : SpanFeatureComponent (atomOwner ⟨10298,by decide⟩) 136 (⟨484801811,707788800,by decide,by decide⟩ : ℚ) (⟨143645847,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10298_valid endpointValue10299_valid endpointPass10298_10
theorem atomReplay10298 : Numerics.SpanFeatureBounds (atomOwner ⟨10298,by decide⟩) (atomSpan ⟨10298,by decide⟩) (atomLeft ⟨10298,by decide⟩) (atomRight ⟨10298,by decide⟩) := by
  have hs : atomSpan ⟨10298,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10298,by decide⟩ = (⟨484801811,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10298,by decide⟩ = (⟨143645847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10298_0_0j0
  · exact n10298_0_0j1
  · exact n10298_0_0j2
  · exact n10298_0_0j3
  · exact n10298_0_0j4
  · exact n10298_0_0j5
  · exact n10298_0_0j6
  · exact n10298_0_0j7
  · exact n10298_0_0j8
  · exact n10298_0_0j9
  · exact n10298_0_0j10
private theorem n10299_0_0j0 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t0
private theorem n10299_0_0j1 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t1
private theorem n10299_0_0j2 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t2
private theorem n10299_0_0j3 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t3
private theorem n10299_0_0j5 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t5
private theorem n10299_0_0j6 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10299_0_0v (fun _ => activeSpan136) n10299_0_0t6
private theorem n10299_0_0j7 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t7
private theorem n10299_0_0j8 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t8
private theorem n10299_0_0j9 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10299_0_0v (by simp) n10299_0_0t9
private theorem n10299_0_0j4 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10299_valid endpointValue10300_valid endpointPass10299_4
private theorem n10299_0_0j10 : SpanFeatureComponent (atomOwner ⟨10299,by decide⟩) 136 (⟨143645847,209715200,by decide,by decide⟩ : ℚ) (⟨60600941,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10299_valid endpointValue10300_valid endpointPass10299_10
theorem atomReplay10299 : Numerics.SpanFeatureBounds (atomOwner ⟨10299,by decide⟩) (atomSpan ⟨10299,by decide⟩) (atomLeft ⟨10299,by decide⟩) (atomRight ⟨10299,by decide⟩) := by
  have hs : atomSpan ⟨10299,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10299,by decide⟩ = (⟨143645847,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10299,by decide⟩ = (⟨60600941,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10299_0_0j0
  · exact n10299_0_0j1
  · exact n10299_0_0j2
  · exact n10299_0_0j3
  · exact n10299_0_0j4
  · exact n10299_0_0j5
  · exact n10299_0_0j6
  · exact n10299_0_0j7
  · exact n10299_0_0j8
  · exact n10299_0_0j9
  · exact n10299_0_0j10
private theorem n10300_0_0j0 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t0
private theorem n10300_0_0j1 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t1
private theorem n10300_0_0j2 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t2
private theorem n10300_0_0j3 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t3
private theorem n10300_0_0j5 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t5
private theorem n10300_0_0j6 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10300_0_0v (fun _ => activeSpan136) n10300_0_0t6
private theorem n10300_0_0j7 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t7
private theorem n10300_0_0j8 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t8
private theorem n10300_0_0j9 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10300_0_0v (by simp) n10300_0_0t9
private theorem n10300_0_0j4 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10300_valid endpointValue10301_valid endpointPass10300_4
private theorem n10300_0_0j10 : SpanFeatureComponent (atomOwner ⟨10300,by decide⟩) 136 (⟨60600941,88473600,by decide,by decide⟩ : ℚ) (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10300_valid endpointValue10301_valid endpointPass10300_10
theorem atomReplay10300 : Numerics.SpanFeatureBounds (atomOwner ⟨10300,by decide⟩) (atomSpan ⟨10300,by decide⟩) (atomLeft ⟨10300,by decide⟩) (atomRight ⟨10300,by decide⟩) := by
  have hs : atomSpan ⟨10300,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10300,by decide⟩ = (⟨60600941,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10300,by decide⟩ = (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10300_0_0j0
  · exact n10300_0_0j1
  · exact n10300_0_0j2
  · exact n10300_0_0j3
  · exact n10300_0_0j4
  · exact n10300_0_0j5
  · exact n10300_0_0j6
  · exact n10300_0_0j7
  · exact n10300_0_0j8
  · exact n10300_0_0j9
  · exact n10300_0_0j10
private theorem n10301_0_0j0 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t0
private theorem n10301_0_0j1 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t1
private theorem n10301_0_0j2 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t2
private theorem n10301_0_0j3 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t3
private theorem n10301_0_0j5 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t5
private theorem n10301_0_0j6 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10301_0_0v (fun _ => activeSpan136) n10301_0_0t6
private theorem n10301_0_0j7 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t7
private theorem n10301_0_0j8 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t8
private theorem n10301_0_0j9 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10301_0_0v (by simp) n10301_0_0t9
private theorem n10301_0_0j4 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10301_valid endpointValue10302_valid endpointPass10301_4
private theorem n10301_0_0j10 : SpanFeatureComponent (atomOwner ⟨10301,by decide⟩) 136 (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) (⟨17956027,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10301_valid endpointValue10302_valid endpointPass10301_10
theorem atomReplay10301 : Numerics.SpanFeatureBounds (atomOwner ⟨10301,by decide⟩) (atomSpan ⟨10301,by decide⟩) (atomLeft ⟨10301,by decide⟩) (atomRight ⟨10301,by decide⟩) := by
  have hs : atomSpan ⟨10301,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10301,by decide⟩ = (⟨3878481547,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10301,by decide⟩ = (⟨17956027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10301_0_0j0
  · exact n10301_0_0j1
  · exact n10301_0_0j2
  · exact n10301_0_0j3
  · exact n10301_0_0j4
  · exact n10301_0_0j5
  · exact n10301_0_0j6
  · exact n10301_0_0j7
  · exact n10301_0_0j8
  · exact n10301_0_0j9
  · exact n10301_0_0j10
private theorem n10302_0_0j0 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t0
private theorem n10302_0_0j1 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t1
private theorem n10302_0_0j2 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t2
private theorem n10302_0_0j3 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t3
private theorem n10302_0_0j5 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t5
private theorem n10302_0_0j6 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10302_0_0v (fun _ => activeSpan136) n10302_0_0t6
private theorem n10302_0_0j7 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t7
private theorem n10302_0_0j8 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t8
private theorem n10302_0_0j9 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10302_0_0v (by simp) n10302_0_0t9
private theorem n10302_0_0j4 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10302_valid endpointValue10303_valid endpointPass10302_4
private theorem n10302_0_0j10 : SpanFeatureComponent (atomOwner ⟨10302,by decide⟩) 136 (⟨17956027,26214400,by decide,by decide⟩ : ℚ) (⟨946909,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10302_valid endpointValue10303_valid endpointPass10302_10
theorem atomReplay10302 : Numerics.SpanFeatureBounds (atomOwner ⟨10302,by decide⟩) (atomSpan ⟨10302,by decide⟩) (atomLeft ⟨10302,by decide⟩) (atomRight ⟨10302,by decide⟩) := by
  have hs : atomSpan ⟨10302,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10302,by decide⟩ = (⟨17956027,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10302,by decide⟩ = (⟨946909,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10302_0_0j0
  · exact n10302_0_0j1
  · exact n10302_0_0j2
  · exact n10302_0_0j3
  · exact n10302_0_0j4
  · exact n10302_0_0j5
  · exact n10302_0_0j6
  · exact n10302_0_0j7
  · exact n10302_0_0j8
  · exact n10302_0_0j9
  · exact n10302_0_0j10
private theorem n10303_0_0j0 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t0
private theorem n10303_0_0j1 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t1
private theorem n10303_0_0j2 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t2
private theorem n10303_0_0j3 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t3
private theorem n10303_0_0j5 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t5
private theorem n10303_0_0j6 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10303_0_0v (fun _ => activeSpan136) n10303_0_0t6
private theorem n10303_0_0j7 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t7
private theorem n10303_0_0j8 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t8
private theorem n10303_0_0j9 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10303_0_0v (by simp) n10303_0_0t9
private theorem n10303_0_0j4 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10303_valid endpointValue10304_valid endpointPass10303_4
private theorem n10303_0_0j10 : SpanFeatureComponent (atomOwner ⟨10303,by decide⟩) 136 (⟨946909,1382400,by decide,by decide⟩ : ℚ) (⟨484821559,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10303_valid endpointValue10304_valid endpointPass10303_10
theorem atomReplay10303 : Numerics.SpanFeatureBounds (atomOwner ⟨10303,by decide⟩) (atomSpan ⟨10303,by decide⟩) (atomLeft ⟨10303,by decide⟩) (atomRight ⟨10303,by decide⟩) := by
  have hs : atomSpan ⟨10303,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10303,by decide⟩ = (⟨946909,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10303,by decide⟩ = (⟨484821559,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10303_0_0j0
  · exact n10303_0_0j1
  · exact n10303_0_0j2
  · exact n10303_0_0j3
  · exact n10303_0_0j4
  · exact n10303_0_0j5
  · exact n10303_0_0j6
  · exact n10303_0_0j7
  · exact n10303_0_0j8
  · exact n10303_0_0j9
  · exact n10303_0_0j10

theorem replayPart321 : CoversIndices AtomReplayed 10272 10304 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10272 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10272
  · intro h
    exact atomReplay10273
  · intro h
    exact atomReplay10274
  · intro h
    exact atomReplay10275
  · intro h
    exact atomReplay10276
  · intro h
    exact atomReplay10277
  · intro h
    exact atomReplay10278
  · intro h
    exact atomReplay10279
  · intro h
    exact atomReplay10280
  · intro h
    exact atomReplay10281
  · intro h
    exact atomReplay10282
  · intro h
    exact atomReplay10283
  · intro h
    exact atomReplay10284
  · intro h
    exact atomReplay10285
  · intro h
    exact atomReplay10286
  · intro h
    exact atomReplay10287
  · intro h
    exact atomReplay10288
  · intro h
    exact atomReplay10289
  · intro h
    exact atomReplay10290
  · intro h
    exact atomReplay10291
  · intro h
    exact atomReplay10292
  · intro h
    exact atomReplay10293
  · intro h
    exact atomReplay10294
  · intro h
    exact atomReplay10295
  · intro h
    exact atomReplay10296
  · intro h
    exact atomReplay10297
  · intro h
    exact atomReplay10298
  · intro h
    exact atomReplay10299
  · intro h
    exact atomReplay10300
  · intro h
    exact atomReplay10301
  · intro h
    exact atomReplay10302
  · intro h
    exact atomReplay10303
end Frankl.CertificateFeature
