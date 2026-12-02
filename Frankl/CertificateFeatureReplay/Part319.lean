import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part319
import Frankl.CertificateFeatureReplay.Part317
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10208_0_0j0 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t0
private theorem n10208_0_0j1 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t1
private theorem n10208_0_0j2 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t2
private theorem n10208_0_0j3 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t3
private theorem n10208_0_0j5 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t5
private theorem n10208_0_0j6 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10208_0_0v (fun _ => activeSpan136) n10208_0_0t6
private theorem n10208_0_0j7 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t7
private theorem n10208_0_0j8 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t8
private theorem n10208_0_0j9 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10208_0_0v (by simp) n10208_0_0t9
private theorem n10208_0_0j4 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10208_valid endpointValue10209_valid endpointPass10208_4
private theorem n10208_0_0j10 : SpanFeatureComponent (atomOwner ⟨10208,by decide⟩) 136 (⟨484491709,707788800,by decide,by decide⟩ : ℚ) (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10208_valid endpointValue10209_valid endpointPass10208_10
theorem atomReplay10208 : Numerics.SpanFeatureBounds (atomOwner ⟨10208,by decide⟩) (atomSpan ⟨10208,by decide⟩) (atomLeft ⟨10208,by decide⟩) (atomRight ⟨10208,by decide⟩) := by
  have hs : atomSpan ⟨10208,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10208,by decide⟩ = (⟨484491709,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10208,by decide⟩ = (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10208_0_0j0
  · exact n10208_0_0j1
  · exact n10208_0_0j2
  · exact n10208_0_0j3
  · exact n10208_0_0j4
  · exact n10208_0_0j5
  · exact n10208_0_0j6
  · exact n10208_0_0j7
  · exact n10208_0_0j8
  · exact n10208_0_0j9
  · exact n10208_0_0j10
private theorem n10209_0_0j0 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t0
private theorem n10209_0_0j1 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t1
private theorem n10209_0_0j2 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t2
private theorem n10209_0_0j3 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t3
private theorem n10209_0_0j5 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t5
private theorem n10209_0_0j6 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10209_0_0v (fun _ => activeSpan136) n10209_0_0t6
private theorem n10209_0_0j7 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t7
private theorem n10209_0_0j8 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t8
private theorem n10209_0_0j9 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10209_0_0v (by simp) n10209_0_0t9
private theorem n10209_0_0j4 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10209_valid endpointValue10210_valid endpointPass10209_4
private theorem n10209_0_0j10 : SpanFeatureComponent (atomOwner ⟨10209,by decide⟩) 136 (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10209_valid endpointValue10210_valid endpointPass10209_10
theorem atomReplay10209 : Numerics.SpanFeatureBounds (atomOwner ⟨10209,by decide⟩) (atomSpan ⟨10209,by decide⟩) (atomLeft ⟨10209,by decide⟩) (atomRight ⟨10209,by decide⟩) := by
  have hs : atomSpan ⟨10209,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10209,by decide⟩ = (⟨1148434961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10209,by decide⟩ = (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10209_0_0j0
  · exact n10209_0_0j1
  · exact n10209_0_0j2
  · exact n10209_0_0j3
  · exact n10209_0_0j4
  · exact n10209_0_0j5
  · exact n10209_0_0j6
  · exact n10209_0_0j7
  · exact n10209_0_0j8
  · exact n10209_0_0j9
  · exact n10209_0_0j10
private theorem n10210_0_0j0 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t0
private theorem n10210_0_0j1 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t1
private theorem n10210_0_0j2 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t2
private theorem n10210_0_0j3 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t3
private theorem n10210_0_0j5 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t5
private theorem n10210_0_0j6 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10210_0_0v (fun _ => activeSpan136) n10210_0_0t6
private theorem n10210_0_0j7 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t7
private theorem n10210_0_0j8 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t8
private theorem n10210_0_0j9 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10210_0_0v (by simp) n10210_0_0t9
private theorem n10210_0_0j4 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10210_valid endpointValue10211_valid endpointPass10210_4
private theorem n10210_0_0j10 : SpanFeatureComponent (atomOwner ⟨10210,by decide⟩) 136 (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10210_valid endpointValue10211_valid endpointPass10210_10
theorem atomReplay10210 : Numerics.SpanFeatureBounds (atomOwner ⟨10210,by decide⟩) (atomSpan ⟨10210,by decide⟩) (atomLeft ⟨10210,by decide⟩) (atomRight ⟨10210,by decide⟩) := by
  have hs : atomSpan ⟨10210,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10210,by decide⟩ = (⟨3876002137,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10210,by decide⟩ = (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10210_0_0j0
  · exact n10210_0_0j1
  · exact n10210_0_0j2
  · exact n10210_0_0j3
  · exact n10210_0_0j4
  · exact n10210_0_0j5
  · exact n10210_0_0j6
  · exact n10210_0_0j7
  · exact n10210_0_0j8
  · exact n10210_0_0j9
  · exact n10210_0_0j10
private theorem n10211_0_0j0 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t0
private theorem n10211_0_0j1 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t1
private theorem n10211_0_0j2 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t2
private theorem n10211_0_0j3 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t3
private theorem n10211_0_0j5 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t5
private theorem n10211_0_0j6 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10211_0_0v (fun _ => activeSpan136) n10211_0_0t6
private theorem n10211_0_0j7 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t7
private theorem n10211_0_0j8 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t8
private theorem n10211_0_0j9 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10211_0_0v (by simp) n10211_0_0t9
private theorem n10211_0_0j4 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10211_valid endpointValue10212_valid endpointPass10211_4
private theorem n10211_0_0j10 : SpanFeatureComponent (atomOwner ⟨10211,by decide⟩) 136 (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) (⟨280387,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10211_valid endpointValue10212_valid endpointPass10211_10
theorem atomReplay10211 : Numerics.SpanFeatureBounds (atomOwner ⟨10211,by decide⟩) (atomSpan ⟨10211,by decide⟩) (atomLeft ⟨10211,by decide⟩) (atomRight ⟨10211,by decide⟩) := by
  have hs : atomSpan ⟨10211,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10211,by decide⟩ = (⟨31008288817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10211,by decide⟩ = (⟨280387,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10211_0_0j0
  · exact n10211_0_0j1
  · exact n10211_0_0j2
  · exact n10211_0_0j3
  · exact n10211_0_0j4
  · exact n10211_0_0j5
  · exact n10211_0_0j6
  · exact n10211_0_0j7
  · exact n10211_0_0j8
  · exact n10211_0_0j9
  · exact n10211_0_0j10
private theorem n10212_0_0j0 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t0
private theorem n10212_0_0j1 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t1
private theorem n10212_0_0j2 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t2
private theorem n10212_0_0j3 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t3
private theorem n10212_0_0j5 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t5
private theorem n10212_0_0j6 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10212_0_0v (fun _ => activeSpan136) n10212_0_0t6
private theorem n10212_0_0j7 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t7
private theorem n10212_0_0j8 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t8
private theorem n10212_0_0j9 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10212_0_0v (by simp) n10212_0_0t9
private theorem n10212_0_0j4 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10212_valid endpointValue10213_valid endpointPass10212_4
private theorem n10212_0_0j10 : SpanFeatureComponent (atomOwner ⟨10212,by decide⟩) 136 (⟨280387,409600,by decide,by decide⟩ : ℚ) (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10212_valid endpointValue10213_valid endpointPass10212_10
theorem atomReplay10212 : Numerics.SpanFeatureBounds (atomOwner ⟨10212,by decide⟩) (atomSpan ⟨10212,by decide⟩) (atomLeft ⟨10212,by decide⟩) (atomRight ⟨10212,by decide⟩) := by
  have hs : atomSpan ⟨10212,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10212,by decide⟩ = (⟨280387,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10212,by decide⟩ = (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10212_0_0j0
  · exact n10212_0_0j1
  · exact n10212_0_0j2
  · exact n10212_0_0j3
  · exact n10212_0_0j4
  · exact n10212_0_0j5
  · exact n10212_0_0j6
  · exact n10212_0_0j7
  · exact n10212_0_0j8
  · exact n10212_0_0j9
  · exact n10212_0_0j10
private theorem n10213_0_0j0 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t0
private theorem n10213_0_0j1 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t1
private theorem n10213_0_0j2 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t2
private theorem n10213_0_0j3 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t3
private theorem n10213_0_0j5 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t5
private theorem n10213_0_0j6 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10213_0_0v (fun _ => activeSpan136) n10213_0_0t6
private theorem n10213_0_0j7 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t7
private theorem n10213_0_0j8 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t8
private theorem n10213_0_0j9 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10213_0_0v (by simp) n10213_0_0t9
private theorem n10213_0_0j4 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10213_valid endpointValue10214_valid endpointPass10213_4
private theorem n10213_0_0j10 : SpanFeatureComponent (atomOwner ⟨10213,by decide⟩) 136 (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10213_valid endpointValue10214_valid endpointPass10213_10
theorem atomReplay10213 : Numerics.SpanFeatureBounds (atomOwner ⟨10213,by decide⟩) (atomSpan ⟨10213,by decide⟩) (atomLeft ⟨10213,by decide⟩) (atomRight ⟨10213,by decide⟩) := by
  have hs : atomSpan ⟨10213,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10213,by decide⟩ = (⟨31008827951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10213,by decide⟩ = (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10213_0_0j0
  · exact n10213_0_0j1
  · exact n10213_0_0j2
  · exact n10213_0_0j3
  · exact n10213_0_0j4
  · exact n10213_0_0j5
  · exact n10213_0_0j6
  · exact n10213_0_0j7
  · exact n10213_0_0j8
  · exact n10213_0_0j9
  · exact n10213_0_0j10
private theorem n10214_0_0j0 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t0
private theorem n10214_0_0j1 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t1
private theorem n10214_0_0j2 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t2
private theorem n10214_0_0j3 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t3
private theorem n10214_0_0j5 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t5
private theorem n10214_0_0j6 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10214_0_0v (fun _ => activeSpan136) n10214_0_0t6
private theorem n10214_0_0j7 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t7
private theorem n10214_0_0j8 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t8
private theorem n10214_0_0j9 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10214_0_0v (by simp) n10214_0_0t9
private theorem n10214_0_0j4 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10214_valid endpointValue10215_valid endpointPass10214_4
private theorem n10214_0_0j10 : SpanFeatureComponent (atomOwner ⟨10214,by decide⟩) 136 (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10214_valid endpointValue10215_valid endpointPass10214_10
theorem atomReplay10214 : Numerics.SpanFeatureBounds (atomOwner ⟨10214,by decide⟩) (atomSpan ⟨10214,by decide⟩) (atomLeft ⟨10214,by decide⟩) (atomRight ⟨10214,by decide⟩) := by
  have hs : atomSpan ⟨10214,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10214,by decide⟩ = (⟨3876136919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10214,by decide⟩ = (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10214_0_0j0
  · exact n10214_0_0j1
  · exact n10214_0_0j2
  · exact n10214_0_0j3
  · exact n10214_0_0j4
  · exact n10214_0_0j5
  · exact n10214_0_0j6
  · exact n10214_0_0j7
  · exact n10214_0_0j8
  · exact n10214_0_0j9
  · exact n10214_0_0j10
private theorem n10215_0_0j0 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t0
private theorem n10215_0_0j1 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t1
private theorem n10215_0_0j2 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t2
private theorem n10215_0_0j3 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t3
private theorem n10215_0_0j5 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t5
private theorem n10215_0_0j6 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10215_0_0v (fun _ => activeSpan136) n10215_0_0t6
private theorem n10215_0_0j7 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t7
private theorem n10215_0_0j8 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t8
private theorem n10215_0_0j9 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10215_0_0v (by simp) n10215_0_0t9
private theorem n10215_0_0j4 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10215_valid endpointValue10216_valid endpointPass10215_4
private theorem n10215_0_0j10 : SpanFeatureComponent (atomOwner ⟨10215,by decide⟩) 136 (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) (⟨484525403,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10215_valid endpointValue10216_valid endpointPass10215_10
theorem atomReplay10215 : Numerics.SpanFeatureBounds (atomOwner ⟨10215,by decide⟩) (atomSpan ⟨10215,by decide⟩) (atomLeft ⟨10215,by decide⟩) (atomRight ⟨10215,by decide⟩) := by
  have hs : atomSpan ⟨10215,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10215,by decide⟩ = (⟨1148494863,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10215,by decide⟩ = (⟨484525403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10215_0_0j0
  · exact n10215_0_0j1
  · exact n10215_0_0j2
  · exact n10215_0_0j3
  · exact n10215_0_0j4
  · exact n10215_0_0j5
  · exact n10215_0_0j6
  · exact n10215_0_0j7
  · exact n10215_0_0j8
  · exact n10215_0_0j9
  · exact n10215_0_0j10
private theorem n10216_0_0j0 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t0
private theorem n10216_0_0j1 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t1
private theorem n10216_0_0j2 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t2
private theorem n10216_0_0j3 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t3
private theorem n10216_0_0j5 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t5
private theorem n10216_0_0j6 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10216_0_0v (fun _ => activeSpan136) n10216_0_0t6
private theorem n10216_0_0j7 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t7
private theorem n10216_0_0j8 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t8
private theorem n10216_0_0j9 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10216_0_0v (by simp) n10216_0_0t9
private theorem n10216_0_0j4 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10216_valid endpointValue10217_valid endpointPass10216_4
private theorem n10216_0_0j10 : SpanFeatureComponent (atomOwner ⟨10216,by decide⟩) 136 (⟨484525403,707788800,by decide,by decide⟩ : ℚ) (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10216_valid endpointValue10217_valid endpointPass10216_10
theorem atomReplay10216 : Numerics.SpanFeatureBounds (atomOwner ⟨10216,by decide⟩) (atomSpan ⟨10216,by decide⟩) (atomLeft ⟨10216,by decide⟩) (atomRight ⟨10216,by decide⟩) := by
  have hs : atomSpan ⟨10216,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10216,by decide⟩ = (⟨484525403,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10216,by decide⟩ = (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10216_0_0j0
  · exact n10216_0_0j1
  · exact n10216_0_0j2
  · exact n10216_0_0j3
  · exact n10216_0_0j4
  · exact n10216_0_0j5
  · exact n10216_0_0j6
  · exact n10216_0_0j7
  · exact n10216_0_0j8
  · exact n10216_0_0j9
  · exact n10216_0_0j10
private theorem n10217_0_0j0 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t0
private theorem n10217_0_0j1 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t1
private theorem n10217_0_0j2 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t2
private theorem n10217_0_0j3 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t3
private theorem n10217_0_0j5 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t5
private theorem n10217_0_0j6 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10217_0_0v (fun _ => activeSpan136) n10217_0_0t6
private theorem n10217_0_0j7 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t7
private theorem n10217_0_0j8 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t8
private theorem n10217_0_0j9 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10217_0_0v (by simp) n10217_0_0t9
private theorem n10217_0_0j4 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10217_valid endpointValue10218_valid endpointPass10217_4
private theorem n10217_0_0j10 : SpanFeatureComponent (atomOwner ⟨10217,by decide⟩) 136 (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) (⟨143565511,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10217_valid endpointValue10218_valid endpointPass10217_10
theorem atomReplay10217 : Numerics.SpanFeatureBounds (atomOwner ⟨10217,by decide⟩) (atomSpan ⟨10217,by decide⟩) (atomLeft ⟨10217,by decide⟩) (atomRight ⟨10217,by decide⟩) := by
  have hs : atomSpan ⟨10217,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10217,by decide⟩ = (⟨31009888819,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10217,by decide⟩ = (⟨143565511,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10217_0_0j0
  · exact n10217_0_0j1
  · exact n10217_0_0j2
  · exact n10217_0_0j3
  · exact n10217_0_0j4
  · exact n10217_0_0j5
  · exact n10217_0_0j6
  · exact n10217_0_0j7
  · exact n10217_0_0j8
  · exact n10217_0_0j9
  · exact n10217_0_0j10
private theorem n10218_0_0j0 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t0
private theorem n10218_0_0j1 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t1
private theorem n10218_0_0j2 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t2
private theorem n10218_0_0j3 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t3
private theorem n10218_0_0j5 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t5
private theorem n10218_0_0j6 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10218_0_0v (fun _ => activeSpan136) n10218_0_0t6
private theorem n10218_0_0j7 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t7
private theorem n10218_0_0j8 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t8
private theorem n10218_0_0j9 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10218_0_0v (by simp) n10218_0_0t9
private theorem n10218_0_0j4 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10218_valid endpointValue10219_valid endpointPass10218_4
private theorem n10218_0_0j10 : SpanFeatureComponent (atomOwner ⟨10218,by decide⟩) 136 (⟨143565511,209715200,by decide,by decide⟩ : ℚ) (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10218_valid endpointValue10219_valid endpointPass10218_10
theorem atomReplay10218 : Numerics.SpanFeatureBounds (atomOwner ⟨10218,by decide⟩) (atomSpan ⟨10218,by decide⟩) (atomLeft ⟨10218,by decide⟩) (atomRight ⟨10218,by decide⟩) := by
  have hs : atomSpan ⟨10218,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10218,by decide⟩ = (⟨143565511,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10218,by decide⟩ = (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10218_0_0j0
  · exact n10218_0_0j1
  · exact n10218_0_0j2
  · exact n10218_0_0j3
  · exact n10218_0_0j4
  · exact n10218_0_0j5
  · exact n10218_0_0j6
  · exact n10218_0_0j7
  · exact n10218_0_0j8
  · exact n10218_0_0j9
  · exact n10218_0_0j10
private theorem n10219_0_0j0 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t0
private theorem n10219_0_0j1 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t1
private theorem n10219_0_0j2 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t2
private theorem n10219_0_0j3 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t3
private theorem n10219_0_0j5 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t5
private theorem n10219_0_0j6 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10219_0_0v (fun _ => activeSpan136) n10219_0_0t6
private theorem n10219_0_0j7 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t7
private theorem n10219_0_0j8 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t8
private theorem n10219_0_0j9 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10219_0_0v (by simp) n10219_0_0t9
private theorem n10219_0_0j4 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10219_valid endpointValue10220_valid endpointPass10219_4
private theorem n10219_0_0j10 : SpanFeatureComponent (atomOwner ⟨10219,by decide⟩) 136 (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) (⟨60567713,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10219_valid endpointValue10220_valid endpointPass10219_10
theorem atomReplay10219 : Numerics.SpanFeatureBounds (atomOwner ⟨10219,by decide⟩) (atomSpan ⟨10219,by decide⟩) (atomLeft ⟨10219,by decide⟩) (atomRight ⟨10219,by decide⟩) := by
  have hs : atomSpan ⟨10219,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10219,by decide⟩ = (⟨31010410457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10219,by decide⟩ = (⟨60567713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10219_0_0j0
  · exact n10219_0_0j1
  · exact n10219_0_0j2
  · exact n10219_0_0j3
  · exact n10219_0_0j4
  · exact n10219_0_0j5
  · exact n10219_0_0j6
  · exact n10219_0_0j7
  · exact n10219_0_0j8
  · exact n10219_0_0j9
  · exact n10219_0_0j10
private theorem n10220_0_0j0 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t0
private theorem n10220_0_0j1 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t1
private theorem n10220_0_0j2 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t2
private theorem n10220_0_0j3 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t3
private theorem n10220_0_0j5 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t5
private theorem n10220_0_0j6 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10220_0_0v (fun _ => activeSpan136) n10220_0_0t6
private theorem n10220_0_0j7 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t7
private theorem n10220_0_0j8 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t8
private theorem n10220_0_0j9 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10220_0_0v (by simp) n10220_0_0t9
private theorem n10220_0_0j4 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10220_valid endpointValue10221_valid endpointPass10220_4
private theorem n10220_0_0j10 : SpanFeatureComponent (atomOwner ⟨10220,by decide⟩) 136 (⟨60567713,88473600,by decide,by decide⟩ : ℚ) (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10220_valid endpointValue10221_valid endpointPass10220_10
theorem atomReplay10220 : Numerics.SpanFeatureBounds (atomOwner ⟨10220,by decide⟩) (atomSpan ⟨10220,by decide⟩) (atomLeft ⟨10220,by decide⟩) (atomRight ⟨10220,by decide⟩) := by
  have hs : atomSpan ⟨10220,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10220,by decide⟩ = (⟨60567713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10220,by decide⟩ = (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10220_0_0j0
  · exact n10220_0_0j1
  · exact n10220_0_0j2
  · exact n10220_0_0j3
  · exact n10220_0_0j4
  · exact n10220_0_0j5
  · exact n10220_0_0j6
  · exact n10220_0_0j7
  · exact n10220_0_0j8
  · exact n10220_0_0j9
  · exact n10220_0_0j10
private theorem n10221_0_0j0 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t0
private theorem n10221_0_0j1 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t1
private theorem n10221_0_0j2 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t2
private theorem n10221_0_0j3 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t3
private theorem n10221_0_0j5 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t5
private theorem n10221_0_0j6 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10221_0_0v (fun _ => activeSpan136) n10221_0_0t6
private theorem n10221_0_0j7 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t7
private theorem n10221_0_0j8 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t8
private theorem n10221_0_0j9 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10221_0_0v (by simp) n10221_0_0t9
private theorem n10221_0_0j4 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10221_valid endpointValue10222_valid endpointPass10221_4
private theorem n10221_0_0j10 : SpanFeatureComponent (atomOwner ⟨10221,by decide⟩) 136 (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10221_valid endpointValue10222_valid endpointPass10221_10
theorem atomReplay10221 : Numerics.SpanFeatureBounds (atomOwner ⟨10221,by decide⟩) (atomSpan ⟨10221,by decide⟩) (atomLeft ⟨10221,by decide⟩) (atomRight ⟨10221,by decide⟩) := by
  have hs : atomSpan ⟨10221,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10221,by decide⟩ = (⟨1148552821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10221,by decide⟩ = (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10221_0_0j0
  · exact n10221_0_0j1
  · exact n10221_0_0j2
  · exact n10221_0_0j3
  · exact n10221_0_0j4
  · exact n10221_0_0j5
  · exact n10221_0_0j6
  · exact n10221_0_0j7
  · exact n10221_0_0j8
  · exact n10221_0_0j9
  · exact n10221_0_0j10
private theorem n10222_0_0j0 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t0
private theorem n10222_0_0j1 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t1
private theorem n10222_0_0j2 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t2
private theorem n10222_0_0j3 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t3
private theorem n10222_0_0j5 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t5
private theorem n10222_0_0j6 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10222_0_0v (fun _ => activeSpan136) n10222_0_0t6
private theorem n10222_0_0j7 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t7
private theorem n10222_0_0j8 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t8
private theorem n10222_0_0j9 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10222_0_0v (by simp) n10222_0_0t9
private theorem n10222_0_0j4 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10222_valid endpointValue10223_valid endpointPass10222_4
private theorem n10222_0_0j10 : SpanFeatureComponent (atomOwner ⟨10222,by decide⟩) 136 (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10222_valid endpointValue10223_valid endpointPass10222_10
theorem atomReplay10222 : Numerics.SpanFeatureBounds (atomOwner ⟨10222,by decide⟩) (atomSpan ⟨10222,by decide⟩) (atomLeft ⟨10222,by decide⟩) (atomRight ⟨10222,by decide⟩) := by
  have hs : atomSpan ⟨10222,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10222,by decide⟩ = (⟨3876397723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10222,by decide⟩ = (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10222_0_0j0
  · exact n10222_0_0j1
  · exact n10222_0_0j2
  · exact n10222_0_0j3
  · exact n10222_0_0j4
  · exact n10222_0_0j5
  · exact n10222_0_0j6
  · exact n10222_0_0j7
  · exact n10222_0_0j8
  · exact n10222_0_0j9
  · exact n10222_0_0j10
private theorem n10223_0_0j0 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t0
private theorem n10223_0_0j1 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t1
private theorem n10223_0_0j2 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t2
private theorem n10223_0_0j3 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t3
private theorem n10223_0_0j5 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t5
private theorem n10223_0_0j6 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10223_0_0v (fun _ => activeSpan136) n10223_0_0t6
private theorem n10223_0_0j7 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t7
private theorem n10223_0_0j8 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t8
private theorem n10223_0_0j9 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10223_0_0v (by simp) n10223_0_0t9
private theorem n10223_0_0j4 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10223_valid endpointValue10224_valid endpointPass10223_4
private theorem n10223_0_0j10 : SpanFeatureComponent (atomOwner ⟨10223,by decide⟩) 136 (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) (⟨17946579,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10223_valid endpointValue10224_valid endpointPass10223_10
theorem atomReplay10223 : Numerics.SpanFeatureBounds (atomOwner ⟨10223,by decide⟩) (atomSpan ⟨10223,by decide⟩) (atomLeft ⟨10223,by decide⟩) (atomRight ⟨10223,by decide⟩) := by
  have hs : atomSpan ⟨10223,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10223,by decide⟩ = (⟨31011435901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10223,by decide⟩ = (⟨17946579,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10223_0_0j0
  · exact n10223_0_0j1
  · exact n10223_0_0j2
  · exact n10223_0_0j3
  · exact n10223_0_0j4
  · exact n10223_0_0j5
  · exact n10223_0_0j6
  · exact n10223_0_0j7
  · exact n10223_0_0j8
  · exact n10223_0_0j9
  · exact n10223_0_0j10
private theorem n10224_0_0j0 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t0
private theorem n10224_0_0j1 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t1
private theorem n10224_0_0j2 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t2
private theorem n10224_0_0j3 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t3
private theorem n10224_0_0j5 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t5
private theorem n10224_0_0j6 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10224_0_0v (fun _ => activeSpan136) n10224_0_0t6
private theorem n10224_0_0j7 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t7
private theorem n10224_0_0j8 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t8
private theorem n10224_0_0j9 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10224_0_0v (by simp) n10224_0_0t9
private theorem n10224_0_0j4 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10224_valid endpointValue10225_valid endpointPass10224_4
private theorem n10224_0_0j10 : SpanFeatureComponent (atomOwner ⟨10224,by decide⟩) 136 (⟨17946579,26214400,by decide,by decide⟩ : ℚ) (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10224_valid endpointValue10225_valid endpointPass10224_10
theorem atomReplay10224 : Numerics.SpanFeatureBounds (atomOwner ⟨10224,by decide⟩) (atomSpan ⟨10224,by decide⟩) (atomLeft ⟨10224,by decide⟩) (atomRight ⟨10224,by decide⟩) := by
  have hs : atomSpan ⟨10224,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10224,by decide⟩ = (⟨17946579,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10224,by decide⟩ = (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10224_0_0j0
  · exact n10224_0_0j1
  · exact n10224_0_0j2
  · exact n10224_0_0j3
  · exact n10224_0_0j4
  · exact n10224_0_0j5
  · exact n10224_0_0j6
  · exact n10224_0_0j7
  · exact n10224_0_0j8
  · exact n10224_0_0j9
  · exact n10224_0_0j10
private theorem n10225_0_0j0 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t0
private theorem n10225_0_0j1 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t1
private theorem n10225_0_0j2 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t2
private theorem n10225_0_0j3 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t3
private theorem n10225_0_0j5 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t5
private theorem n10225_0_0j6 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10225_0_0v (fun _ => activeSpan136) n10225_0_0t6
private theorem n10225_0_0j7 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t7
private theorem n10225_0_0j8 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t8
private theorem n10225_0_0j9 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10225_0_0v (by simp) n10225_0_0t9
private theorem n10225_0_0j4 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10225_valid endpointValue10226_valid endpointPass10225_4
private theorem n10225_0_0j10 : SpanFeatureComponent (atomOwner ⟨10225,by decide⟩) 136 (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10225_valid endpointValue10226_valid endpointPass10225_10
theorem atomReplay10225 : Numerics.SpanFeatureBounds (atomOwner ⟨10225,by decide⟩) (atomSpan ⟨10225,by decide⟩) (atomLeft ⟨10225,by decide⟩) (atomRight ⟨10225,by decide⟩) := by
  have hs : atomSpan ⟨10225,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10225,by decide⟩ = (⟨31011939611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10225,by decide⟩ = (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10225_0_0j0
  · exact n10225_0_0j1
  · exact n10225_0_0j2
  · exact n10225_0_0j3
  · exact n10225_0_0j4
  · exact n10225_0_0j5
  · exact n10225_0_0j6
  · exact n10225_0_0j7
  · exact n10225_0_0j8
  · exact n10225_0_0j9
  · exact n10225_0_0j10
private theorem n10226_0_0j0 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t0
private theorem n10226_0_0j1 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t1
private theorem n10226_0_0j2 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t2
private theorem n10226_0_0j3 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t3
private theorem n10226_0_0j5 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t5
private theorem n10226_0_0j6 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10226_0_0v (fun _ => activeSpan136) n10226_0_0t6
private theorem n10226_0_0j7 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t7
private theorem n10226_0_0j8 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t8
private theorem n10226_0_0j9 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10226_0_0v (by simp) n10226_0_0t9
private theorem n10226_0_0j4 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10226_valid endpointValue10227_valid endpointPass10226_4
private theorem n10226_0_0j10 : SpanFeatureComponent (atomOwner ⟨10226,by decide⟩) 136 (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10226_valid endpointValue10227_valid endpointPass10226_10
theorem atomReplay10226 : Numerics.SpanFeatureBounds (atomOwner ⟨10226,by decide⟩) (atomSpan ⟨10226,by decide⟩) (atomLeft ⟨10226,by decide⟩) (atomRight ⟨10226,by decide⟩) := by
  have hs : atomSpan ⟨10226,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10226,by decide⟩ = (⟨3876523649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10226,by decide⟩ = (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10226_0_0j0
  · exact n10226_0_0j1
  · exact n10226_0_0j2
  · exact n10226_0_0j3
  · exact n10226_0_0j4
  · exact n10226_0_0j5
  · exact n10226_0_0j6
  · exact n10226_0_0j7
  · exact n10226_0_0j8
  · exact n10226_0_0j9
  · exact n10226_0_0j10
private theorem n10227_0_0j0 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t0
private theorem n10227_0_0j1 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t1
private theorem n10227_0_0j2 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t2
private theorem n10227_0_0j3 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t3
private theorem n10227_0_0j5 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t5
private theorem n10227_0_0j6 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10227_0_0v (fun _ => activeSpan136) n10227_0_0t6
private theorem n10227_0_0j7 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t7
private theorem n10227_0_0j8 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t8
private theorem n10227_0_0j9 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10227_0_0v (by simp) n10227_0_0t9
private theorem n10227_0_0j4 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10227_valid endpointValue10228_valid endpointPass10227_4
private theorem n10227_0_0j10 : SpanFeatureComponent (atomOwner ⟨10227,by decide⟩) 136 (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) (⟨3697,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10227_valid endpointValue10228_valid endpointPass10227_10
theorem atomReplay10227 : Numerics.SpanFeatureBounds (atomOwner ⟨10227,by decide⟩) (atomSpan ⟨10227,by decide⟩) (atomLeft ⟨10227,by decide⟩) (atomRight ⟨10227,by decide⟩) := by
  have hs : atomSpan ⟨10227,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10227,by decide⟩ = (⟨1148608787,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10227,by decide⟩ = (⟨3697,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10227_0_0j0
  · exact n10227_0_0j1
  · exact n10227_0_0j2
  · exact n10227_0_0j3
  · exact n10227_0_0j4
  · exact n10227_0_0j5
  · exact n10227_0_0j6
  · exact n10227_0_0j7
  · exact n10227_0_0j8
  · exact n10227_0_0j9
  · exact n10227_0_0j10
private theorem n10228_0_0j0 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t0
private theorem n10228_0_0j1 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t1
private theorem n10228_0_0j2 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t2
private theorem n10228_0_0j3 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t3
private theorem n10228_0_0j5 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t5
private theorem n10228_0_0j6 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10228_0_0v (fun _ => activeSpan136) n10228_0_0t6
private theorem n10228_0_0j7 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t7
private theorem n10228_0_0j8 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t8
private theorem n10228_0_0j9 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10228_0_0v (by simp) n10228_0_0t9
private theorem n10228_0_0j4 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10228_valid endpointValue10229_valid endpointPass10228_4
private theorem n10228_0_0j10 : SpanFeatureComponent (atomOwner ⟨10228,by decide⟩) 136 (⟨3697,5400,by decide,by decide⟩ : ℚ) (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10228_valid endpointValue10229_valid endpointPass10228_10
theorem atomReplay10228 : Numerics.SpanFeatureBounds (atomOwner ⟨10228,by decide⟩) (atomSpan ⟨10228,by decide⟩) (atomLeft ⟨10228,by decide⟩) (atomRight ⟨10228,by decide⟩) := by
  have hs : atomSpan ⟨10228,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10228,by decide⟩ = (⟨3697,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10228,by decide⟩ = (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10228_0_0j0
  · exact n10228_0_0j1
  · exact n10228_0_0j2
  · exact n10228_0_0j3
  · exact n10228_0_0j4
  · exact n10228_0_0j5
  · exact n10228_0_0j6
  · exact n10228_0_0j7
  · exact n10228_0_0j8
  · exact n10228_0_0j9
  · exact n10228_0_0j10
private theorem n10229_0_0j0 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t0
private theorem n10229_0_0j1 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t1
private theorem n10229_0_0j2 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t2
private theorem n10229_0_0j3 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t3
private theorem n10229_0_0j5 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t5
private theorem n10229_0_0j6 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10229_0_0v (fun _ => activeSpan136) n10229_0_0t6
private theorem n10229_0_0j7 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t7
private theorem n10229_0_0j8 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t8
private theorem n10229_0_0j9 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10229_0_0v (by simp) n10229_0_0t9
private theorem n10229_0_0j4 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10229_valid endpointValue10230_valid endpointPass10229_4
private theorem n10229_0_0j10 : SpanFeatureComponent (atomOwner ⟨10229,by decide⟩) 136 (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) (⟨143579501,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10229_valid endpointValue10230_valid endpointPass10229_10
theorem atomReplay10229 : Numerics.SpanFeatureBounds (atomOwner ⟨10229,by decide⟩) (atomSpan ⟨10229,by decide⟩) (atomLeft ⟨10229,by decide⟩) (atomRight ⟨10229,by decide⟩) := by
  have hs : atomSpan ⟨10229,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10229,by decide⟩ = (⟨31012928767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10229,by decide⟩ = (⟨143579501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10229_0_0j0
  · exact n10229_0_0j1
  · exact n10229_0_0j2
  · exact n10229_0_0j3
  · exact n10229_0_0j4
  · exact n10229_0_0j5
  · exact n10229_0_0j6
  · exact n10229_0_0j7
  · exact n10229_0_0j8
  · exact n10229_0_0j9
  · exact n10229_0_0j10
private theorem n10230_0_0j0 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t0
private theorem n10230_0_0j1 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t1
private theorem n10230_0_0j2 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t2
private theorem n10230_0_0j3 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t3
private theorem n10230_0_0j5 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t5
private theorem n10230_0_0j6 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10230_0_0v (fun _ => activeSpan136) n10230_0_0t6
private theorem n10230_0_0j7 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t7
private theorem n10230_0_0j8 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t8
private theorem n10230_0_0j9 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10230_0_0v (by simp) n10230_0_0t9
private theorem n10230_0_0j4 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10230_valid endpointValue10231_valid endpointPass10230_4
private theorem n10230_0_0j10 : SpanFeatureComponent (atomOwner ⟨10230,by decide⟩) 136 (⟨143579501,209715200,by decide,by decide⟩ : ℚ) (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10230_valid endpointValue10231_valid endpointPass10230_10
theorem atomReplay10230 : Numerics.SpanFeatureBounds (atomOwner ⟨10230,by decide⟩) (atomSpan ⟨10230,by decide⟩) (atomLeft ⟨10230,by decide⟩) (atomRight ⟨10230,by decide⟩) := by
  have hs : atomSpan ⟨10230,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10230,by decide⟩ = (⟨143579501,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10230,by decide⟩ = (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10230_0_0j0
  · exact n10230_0_0j1
  · exact n10230_0_0j2
  · exact n10230_0_0j3
  · exact n10230_0_0j4
  · exact n10230_0_0j5
  · exact n10230_0_0j6
  · exact n10230_0_0j7
  · exact n10230_0_0j8
  · exact n10230_0_0j9
  · exact n10230_0_0j10
private theorem n10231_0_0j0 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t0
private theorem n10231_0_0j1 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t1
private theorem n10231_0_0j2 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t2
private theorem n10231_0_0j3 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t3
private theorem n10231_0_0j5 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t5
private theorem n10231_0_0j6 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10231_0_0v (fun _ => activeSpan136) n10231_0_0t6
private theorem n10231_0_0j7 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t7
private theorem n10231_0_0j8 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t8
private theorem n10231_0_0j9 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10231_0_0v (by simp) n10231_0_0t9
private theorem n10231_0_0j4 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10231_valid endpointValue10232_valid endpointPass10231_4
private theorem n10231_0_0j10 : SpanFeatureComponent (atomOwner ⟨10231,by decide⟩) 136 (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) (⟨484588351,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10231_valid endpointValue10232_valid endpointPass10231_10
theorem atomReplay10231 : Numerics.SpanFeatureBounds (atomOwner ⟨10231,by decide⟩) (atomSpan ⟨10231,by decide⟩) (atomLeft ⟨10231,by decide⟩) (atomRight ⟨10231,by decide⟩) := by
  have hs : atomSpan ⟨10231,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10231,by decide⟩ = (⟨31013414117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10231,by decide⟩ = (⟨484588351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10231_0_0j0
  · exact n10231_0_0j1
  · exact n10231_0_0j2
  · exact n10231_0_0j3
  · exact n10231_0_0j4
  · exact n10231_0_0j5
  · exact n10231_0_0j6
  · exact n10231_0_0j7
  · exact n10231_0_0j8
  · exact n10231_0_0j9
  · exact n10231_0_0j10
private theorem n10232_0_0j0 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t0
private theorem n10232_0_0j1 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t1
private theorem n10232_0_0j2 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t2
private theorem n10232_0_0j3 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t3
private theorem n10232_0_0j5 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t5
private theorem n10232_0_0j6 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10232_0_0v (fun _ => activeSpan136) n10232_0_0t6
private theorem n10232_0_0j7 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t7
private theorem n10232_0_0j8 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t8
private theorem n10232_0_0j9 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10232_0_0v (by simp) n10232_0_0t9
private theorem n10232_0_0j4 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10232_valid endpointValue10233_valid endpointPass10232_4
private theorem n10232_0_0j10 : SpanFeatureComponent (atomOwner ⟨10232,by decide⟩) 136 (⟨484588351,707788800,by decide,by decide⟩ : ℚ) (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10232_valid endpointValue10233_valid endpointPass10232_10
theorem atomReplay10232 : Numerics.SpanFeatureBounds (atomOwner ⟨10232,by decide⟩) (atomSpan ⟨10232,by decide⟩) (atomLeft ⟨10232,by decide⟩) (atomRight ⟨10232,by decide⟩) := by
  have hs : atomSpan ⟨10232,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10232,by decide⟩ = (⟨484588351,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10232,by decide⟩ = (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10232_0_0j0
  · exact n10232_0_0j1
  · exact n10232_0_0j2
  · exact n10232_0_0j3
  · exact n10232_0_0j4
  · exact n10232_0_0j5
  · exact n10232_0_0j6
  · exact n10232_0_0j7
  · exact n10232_0_0j8
  · exact n10232_0_0j9
  · exact n10232_0_0j10
private theorem n10233_0_0j0 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t0
private theorem n10233_0_0j1 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t1
private theorem n10233_0_0j2 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t2
private theorem n10233_0_0j3 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t3
private theorem n10233_0_0j5 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t5
private theorem n10233_0_0j6 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10233_0_0v (fun _ => activeSpan136) n10233_0_0t6
private theorem n10233_0_0j7 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t7
private theorem n10233_0_0j8 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t8
private theorem n10233_0_0j9 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10233_0_0v (by simp) n10233_0_0t9
private theorem n10233_0_0j4 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10233_valid endpointValue10234_valid endpointPass10233_4
private theorem n10233_0_0j10 : SpanFeatureComponent (atomOwner ⟨10233,by decide⟩) 136 (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10233_valid endpointValue10234_valid endpointPass10233_10
theorem atomReplay10233 : Numerics.SpanFeatureBounds (atomOwner ⟨10233,by decide⟩) (atomSpan ⟨10233,by decide⟩) (atomLeft ⟨10233,by decide⟩) (atomRight ⟨10233,by decide⟩) := by
  have hs : atomSpan ⟨10233,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10233,by decide⟩ = (⟨1148662713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10233,by decide⟩ = (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10233_0_0j0
  · exact n10233_0_0j1
  · exact n10233_0_0j2
  · exact n10233_0_0j3
  · exact n10233_0_0j4
  · exact n10233_0_0j5
  · exact n10233_0_0j6
  · exact n10233_0_0j7
  · exact n10233_0_0j8
  · exact n10233_0_0j9
  · exact n10233_0_0j10
private theorem n10234_0_0j0 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t0
private theorem n10234_0_0j1 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t1
private theorem n10234_0_0j2 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t2
private theorem n10234_0_0j3 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t3
private theorem n10234_0_0j5 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t5
private theorem n10234_0_0j6 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10234_0_0v (fun _ => activeSpan136) n10234_0_0t6
private theorem n10234_0_0j7 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t7
private theorem n10234_0_0j8 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t8
private theorem n10234_0_0j9 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10234_0_0v (by simp) n10234_0_0t9
private theorem n10234_0_0j4 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10234_valid endpointValue10235_valid endpointPass10234_4
private theorem n10234_0_0j10 : SpanFeatureComponent (atomOwner ⟨10234,by decide⟩) 136 (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10234_valid endpointValue10235_valid endpointPass10234_10
theorem atomReplay10234 : Numerics.SpanFeatureBounds (atomOwner ⟨10234,by decide⟩) (atomSpan ⟨10234,by decide⟩) (atomLeft ⟨10234,by decide⟩) (atomRight ⟨10234,by decide⟩) := by
  have hs : atomSpan ⟨10234,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10234,by decide⟩ = (⟨3876766309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10234,by decide⟩ = (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10234_0_0j0
  · exact n10234_0_0j1
  · exact n10234_0_0j2
  · exact n10234_0_0j3
  · exact n10234_0_0j4
  · exact n10234_0_0j5
  · exact n10234_0_0j6
  · exact n10234_0_0j7
  · exact n10234_0_0j8
  · exact n10234_0_0j9
  · exact n10234_0_0j10
private theorem n10235_0_0j0 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t0
private theorem n10235_0_0j1 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t1
private theorem n10235_0_0j2 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t2
private theorem n10235_0_0j3 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t3
private theorem n10235_0_0j5 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t5
private theorem n10235_0_0j6 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10235_0_0v (fun _ => activeSpan136) n10235_0_0t6
private theorem n10235_0_0j7 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t7
private theorem n10235_0_0j8 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t8
private theorem n10235_0_0j9 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10235_0_0v (by simp) n10235_0_0t9
private theorem n10235_0_0j4 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10235_valid endpointValue10236_valid endpointPass10235_4
private theorem n10235_0_0j10 : SpanFeatureComponent (atomOwner ⟨10235,by decide⟩) 136 (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) (⟨2243533,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10235_valid endpointValue10236_valid endpointPass10235_10
theorem atomReplay10235 : Numerics.SpanFeatureBounds (atomOwner ⟨10235,by decide⟩) (atomSpan ⟨10235,by decide⟩) (atomLeft ⟨10235,by decide⟩) (atomRight ⟨10235,by decide⟩) := by
  have hs : atomSpan ⟨10235,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10235,by decide⟩ = (⟨31014366121,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10235,by decide⟩ = (⟨2243533,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10235_0_0j0
  · exact n10235_0_0j1
  · exact n10235_0_0j2
  · exact n10235_0_0j3
  · exact n10235_0_0j4
  · exact n10235_0_0j5
  · exact n10235_0_0j6
  · exact n10235_0_0j7
  · exact n10235_0_0j8
  · exact n10235_0_0j9
  · exact n10235_0_0j10
private theorem n10236_0_0j0 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t0
private theorem n10236_0_0j1 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t1
private theorem n10236_0_0j2 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t2
private theorem n10236_0_0j3 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t3
private theorem n10236_0_0j5 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t5
private theorem n10236_0_0j6 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10236_0_0v (fun _ => activeSpan136) n10236_0_0t6
private theorem n10236_0_0j7 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t7
private theorem n10236_0_0j8 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t8
private theorem n10236_0_0j9 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10236_0_0v (by simp) n10236_0_0t9
private theorem n10236_0_0j4 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10236_valid endpointValue10237_valid endpointPass10236_4
private theorem n10236_0_0j10 : SpanFeatureComponent (atomOwner ⟨10236,by decide⟩) 136 (⟨2243533,3276800,by decide,by decide⟩ : ℚ) (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10236_valid endpointValue10237_valid endpointPass10236_10
theorem atomReplay10236 : Numerics.SpanFeatureBounds (atomOwner ⟨10236,by decide⟩) (atomSpan ⟨10236,by decide⟩) (atomLeft ⟨10236,by decide⟩) (atomRight ⟨10236,by decide⟩) := by
  have hs : atomSpan ⟨10236,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10236,by decide⟩ = (⟨2243533,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10236,by decide⟩ = (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10236_0_0j0
  · exact n10236_0_0j1
  · exact n10236_0_0j2
  · exact n10236_0_0j3
  · exact n10236_0_0j4
  · exact n10236_0_0j5
  · exact n10236_0_0j6
  · exact n10236_0_0j7
  · exact n10236_0_0j8
  · exact n10236_0_0j9
  · exact n10236_0_0j10
private theorem n10237_0_0j0 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t0
private theorem n10237_0_0j1 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t1
private theorem n10237_0_0j2 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t2
private theorem n10237_0_0j3 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t3
private theorem n10237_0_0j5 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t5
private theorem n10237_0_0j6 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10237_0_0v (fun _ => activeSpan136) n10237_0_0t6
private theorem n10237_0_0j7 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t7
private theorem n10237_0_0j8 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t8
private theorem n10237_0_0j9 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10237_0_0v (by simp) n10237_0_0t9
private theorem n10237_0_0j4 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10237_valid endpointValue10238_valid endpointPass10237_4
private theorem n10237_0_0j10 : SpanFeatureComponent (atomOwner ⟨10237,by decide⟩) 136 (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10237_valid endpointValue10238_valid endpointPass10237_10
theorem atomReplay10237 : Numerics.SpanFeatureBounds (atomOwner ⟨10237,by decide⟩) (atomSpan ⟨10237,by decide⟩) (atomLeft ⟨10237,by decide⟩) (atomRight ⟨10237,by decide⟩) := by
  have hs : atomSpan ⟨10237,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10237,by decide⟩ = (⟨31014832679,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10237,by decide⟩ = (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10237_0_0j0
  · exact n10237_0_0j1
  · exact n10237_0_0j2
  · exact n10237_0_0j3
  · exact n10237_0_0j4
  · exact n10237_0_0j5
  · exact n10237_0_0j6
  · exact n10237_0_0j7
  · exact n10237_0_0j8
  · exact n10237_0_0j9
  · exact n10237_0_0j10
private theorem n10238_0_0j0 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t0
private theorem n10238_0_0j1 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t1
private theorem n10238_0_0j2 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t2
private theorem n10238_0_0j3 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t3
private theorem n10238_0_0j5 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t5
private theorem n10238_0_0j6 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10238_0_0v (fun _ => activeSpan136) n10238_0_0t6
private theorem n10238_0_0j7 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t7
private theorem n10238_0_0j8 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t8
private theorem n10238_0_0j9 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10238_0_0v (by simp) n10238_0_0t9
private theorem n10238_0_0j4 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10238_valid endpointValue10239_valid endpointPass10238_4
private theorem n10238_0_0j10 : SpanFeatureComponent (atomOwner ⟨10238,by decide⟩) 136 (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10238_valid endpointValue10239_valid endpointPass10238_10
theorem atomReplay10238 : Numerics.SpanFeatureBounds (atomOwner ⟨10238,by decide⟩) (atomSpan ⟨10238,by decide⟩) (atomLeft ⟨10238,by decide⟩) (atomRight ⟨10238,by decide⟩) := by
  have hs : atomSpan ⟨10238,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10238,by decide⟩ = (⟨3876882947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10238,by decide⟩ = (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10238_0_0j0
  · exact n10238_0_0j1
  · exact n10238_0_0j2
  · exact n10238_0_0j3
  · exact n10238_0_0j4
  · exact n10238_0_0j5
  · exact n10238_0_0j6
  · exact n10238_0_0j7
  · exact n10238_0_0j8
  · exact n10238_0_0j9
  · exact n10238_0_0j10
private theorem n10239_0_0j0 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t0
private theorem n10239_0_0j1 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t1
private theorem n10239_0_0j2 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t2
private theorem n10239_0_0j3 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t3
private theorem n10239_0_0j5 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t5
private theorem n10239_0_0j6 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10239_0_0v (fun _ => activeSpan136) n10239_0_0t6
private theorem n10239_0_0j7 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t7
private theorem n10239_0_0j8 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t8
private theorem n10239_0_0j9 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10239_0_0v (by simp) n10239_0_0t9
private theorem n10239_0_0j4 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10239_valid endpointValue10240_valid endpointPass10239_4
private theorem n10239_0_0j10 : SpanFeatureComponent (atomOwner ⟨10239,by decide⟩) 136 (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) (⟨484617509,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10239_valid endpointValue10240_valid endpointPass10239_10
theorem atomReplay10239 : Numerics.SpanFeatureBounds (atomOwner ⟨10239,by decide⟩) (atomSpan ⟨10239,by decide⟩) (atomLeft ⟨10239,by decide⟩) (atomRight ⟨10239,by decide⟩) := by
  have hs : atomSpan ⟨10239,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10239,by decide⟩ = (⟨1148714551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10239,by decide⟩ = (⟨484617509,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10239_0_0j0
  · exact n10239_0_0j1
  · exact n10239_0_0j2
  · exact n10239_0_0j3
  · exact n10239_0_0j4
  · exact n10239_0_0j5
  · exact n10239_0_0j6
  · exact n10239_0_0j7
  · exact n10239_0_0j8
  · exact n10239_0_0j9
  · exact n10239_0_0j10

theorem replayPart319 : CoversIndices AtomReplayed 10208 10240 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10208 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10208
  · intro h
    exact atomReplay10209
  · intro h
    exact atomReplay10210
  · intro h
    exact atomReplay10211
  · intro h
    exact atomReplay10212
  · intro h
    exact atomReplay10213
  · intro h
    exact atomReplay10214
  · intro h
    exact atomReplay10215
  · intro h
    exact atomReplay10216
  · intro h
    exact atomReplay10217
  · intro h
    exact atomReplay10218
  · intro h
    exact atomReplay10219
  · intro h
    exact atomReplay10220
  · intro h
    exact atomReplay10221
  · intro h
    exact atomReplay10222
  · intro h
    exact atomReplay10223
  · intro h
    exact atomReplay10224
  · intro h
    exact atomReplay10225
  · intro h
    exact atomReplay10226
  · intro h
    exact atomReplay10227
  · intro h
    exact atomReplay10228
  · intro h
    exact atomReplay10229
  · intro h
    exact atomReplay10230
  · intro h
    exact atomReplay10231
  · intro h
    exact atomReplay10232
  · intro h
    exact atomReplay10233
  · intro h
    exact atomReplay10234
  · intro h
    exact atomReplay10235
  · intro h
    exact atomReplay10236
  · intro h
    exact atomReplay10237
  · intro h
    exact atomReplay10238
  · intro h
    exact atomReplay10239
end Frankl.CertificateFeature
