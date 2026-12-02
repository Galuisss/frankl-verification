import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part313
import Frankl.CertificateFeatureReplay.Part311
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10016_0_0j0 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t0
private theorem n10016_0_0j1 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t1
private theorem n10016_0_0j2 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t2
private theorem n10016_0_0j3 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t3
private theorem n10016_0_0j5 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t5
private theorem n10016_0_0j6 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10016_0_0v (fun _ => activeSpan136) n10016_0_0t6
private theorem n10016_0_0j7 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t7
private theorem n10016_0_0j8 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t8
private theorem n10016_0_0j9 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10016_0_0v (by simp) n10016_0_0t9
private theorem n10016_0_0j4 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10016_valid endpointValue10017_valid endpointPass10016_4
private theorem n10016_0_0j10 : SpanFeatureComponent (atomOwner ⟨10016,by decide⟩) 136 (⟨483368653,707788800,by decide,by decide⟩ : ℚ) (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10016_valid endpointValue10017_valid endpointPass10016_10
theorem atomReplay10016 : Numerics.SpanFeatureBounds (atomOwner ⟨10016,by decide⟩) (atomSpan ⟨10016,by decide⟩) (atomLeft ⟨10016,by decide⟩) (atomRight ⟨10016,by decide⟩) := by
  have hs : atomSpan ⟨10016,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10016,by decide⟩ = (⟨483368653,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10016,by decide⟩ = (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10016_0_0j0
  · exact n10016_0_0j1
  · exact n10016_0_0j2
  · exact n10016_0_0j3
  · exact n10016_0_0j4
  · exact n10016_0_0j5
  · exact n10016_0_0j6
  · exact n10016_0_0j7
  · exact n10016_0_0j8
  · exact n10016_0_0j9
  · exact n10016_0_0j10
private theorem n10017_0_0j0 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t0
private theorem n10017_0_0j1 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t1
private theorem n10017_0_0j2 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t2
private theorem n10017_0_0j3 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t3
private theorem n10017_0_0j5 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t5
private theorem n10017_0_0j6 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10017_0_0v (fun _ => activeSpan136) n10017_0_0t6
private theorem n10017_0_0j7 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t7
private theorem n10017_0_0j8 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t8
private theorem n10017_0_0j9 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10017_0_0v (by simp) n10017_0_0t9
private theorem n10017_0_0j4 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10017_valid endpointValue10018_valid endpointPass10017_4
private theorem n10017_0_0j10 : SpanFeatureComponent (atomOwner ⟨10017,by decide⟩) 136 (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10017_valid endpointValue10018_valid endpointPass10017_10
theorem atomReplay10017 : Numerics.SpanFeatureBounds (atomOwner ⟨10017,by decide⟩) (atomSpan ⟨10017,by decide⟩) (atomLeft ⟨10017,by decide⟩) (atomRight ⟨10017,by decide⟩) := by
  have hs : atomSpan ⟨10017,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10017,by decide⟩ = (⟨1145778897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10017,by decide⟩ = (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10017_0_0j0
  · exact n10017_0_0j1
  · exact n10017_0_0j2
  · exact n10017_0_0j3
  · exact n10017_0_0j4
  · exact n10017_0_0j5
  · exact n10017_0_0j6
  · exact n10017_0_0j7
  · exact n10017_0_0j8
  · exact n10017_0_0j9
  · exact n10017_0_0j10
private theorem n10018_0_0j0 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t0
private theorem n10018_0_0j1 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t1
private theorem n10018_0_0j2 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t2
private theorem n10018_0_0j3 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t3
private theorem n10018_0_0j5 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t5
private theorem n10018_0_0j6 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10018_0_0v (fun _ => activeSpan136) n10018_0_0t6
private theorem n10018_0_0j7 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t7
private theorem n10018_0_0j8 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t8
private theorem n10018_0_0j9 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10018_0_0v (by simp) n10018_0_0t9
private theorem n10018_0_0j4 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10018_valid endpointValue10019_valid endpointPass10018_4
private theorem n10018_0_0j10 : SpanFeatureComponent (atomOwner ⟨10018,by decide⟩) 136 (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10018_valid endpointValue10019_valid endpointPass10018_10
theorem atomReplay10018 : Numerics.SpanFeatureBounds (atomOwner ⟨10018,by decide⟩) (atomSpan ⟨10018,by decide⟩) (atomLeft ⟨10018,by decide⟩) (atomRight ⟨10018,by decide⟩) := by
  have hs : atomSpan ⟨10018,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10018,by decide⟩ = (⟨3867058297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10018,by decide⟩ = (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10018_0_0j0
  · exact n10018_0_0j1
  · exact n10018_0_0j2
  · exact n10018_0_0j3
  · exact n10018_0_0j4
  · exact n10018_0_0j5
  · exact n10018_0_0j6
  · exact n10018_0_0j7
  · exact n10018_0_0j8
  · exact n10018_0_0j9
  · exact n10018_0_0j10
private theorem n10019_0_0j0 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t0
private theorem n10019_0_0j1 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t1
private theorem n10019_0_0j2 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t2
private theorem n10019_0_0j3 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t3
private theorem n10019_0_0j5 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t5
private theorem n10019_0_0j6 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10019_0_0v (fun _ => activeSpan136) n10019_0_0t6
private theorem n10019_0_0j7 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t7
private theorem n10019_0_0j8 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t8
private theorem n10019_0_0j9 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10019_0_0v (by simp) n10019_0_0t9
private theorem n10019_0_0j4 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10019_valid endpointValue10020_valid endpointPass10019_4
private theorem n10019_0_0j10 : SpanFeatureComponent (atomOwner ⟨10019,by decide⟩) 136 (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) (⟨279743,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10019_valid endpointValue10020_valid endpointPass10019_10
theorem atomReplay10019 : Numerics.SpanFeatureBounds (atomOwner ⟨10019,by decide⟩) (atomSpan ⟨10019,by decide⟩) (atomLeft ⟨10019,by decide⟩) (atomRight ⟨10019,by decide⟩) := by
  have hs : atomSpan ⟨10019,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10019,by decide⟩ = (⟨30936902257,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10019,by decide⟩ = (⟨279743,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10019_0_0j0
  · exact n10019_0_0j1
  · exact n10019_0_0j2
  · exact n10019_0_0j3
  · exact n10019_0_0j4
  · exact n10019_0_0j5
  · exact n10019_0_0j6
  · exact n10019_0_0j7
  · exact n10019_0_0j8
  · exact n10019_0_0j9
  · exact n10019_0_0j10
private theorem n10020_0_0j0 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t0
private theorem n10020_0_0j1 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t1
private theorem n10020_0_0j2 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t2
private theorem n10020_0_0j3 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t3
private theorem n10020_0_0j5 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t5
private theorem n10020_0_0j6 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10020_0_0v (fun _ => activeSpan136) n10020_0_0t6
private theorem n10020_0_0j7 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t7
private theorem n10020_0_0j8 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t8
private theorem n10020_0_0j9 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10020_0_0v (by simp) n10020_0_0t9
private theorem n10020_0_0j4 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10020_valid endpointValue10021_valid endpointPass10020_4
private theorem n10020_0_0j10 : SpanFeatureComponent (atomOwner ⟨10020,by decide⟩) 136 (⟨279743,409600,by decide,by decide⟩ : ℚ) (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10020_valid endpointValue10021_valid endpointPass10020_10
theorem atomReplay10020 : Numerics.SpanFeatureBounds (atomOwner ⟨10020,by decide⟩) (atomSpan ⟨10020,by decide⟩) (atomLeft ⟨10020,by decide⟩) (atomRight ⟨10020,by decide⟩) := by
  have hs : atomSpan ⟨10020,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10020,by decide⟩ = (⟨279743,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10020,by decide⟩ = (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10020_0_0j0
  · exact n10020_0_0j1
  · exact n10020_0_0j2
  · exact n10020_0_0j3
  · exact n10020_0_0j4
  · exact n10020_0_0j5
  · exact n10020_0_0j6
  · exact n10020_0_0j7
  · exact n10020_0_0j8
  · exact n10020_0_0j9
  · exact n10020_0_0j10
private theorem n10021_0_0j0 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t0
private theorem n10021_0_0j1 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t1
private theorem n10021_0_0j2 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t2
private theorem n10021_0_0j3 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t3
private theorem n10021_0_0j5 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t5
private theorem n10021_0_0j6 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10021_0_0v (fun _ => activeSpan136) n10021_0_0t6
private theorem n10021_0_0j7 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t7
private theorem n10021_0_0j8 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t8
private theorem n10021_0_0j9 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10021_0_0v (by simp) n10021_0_0t9
private theorem n10021_0_0j4 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10021_valid endpointValue10022_valid endpointPass10021_4
private theorem n10021_0_0j10 : SpanFeatureComponent (atomOwner ⟨10021,by decide⟩) 136 (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10021_valid endpointValue10022_valid endpointPass10021_10
theorem atomReplay10021 : Numerics.SpanFeatureBounds (atomOwner ⟨10021,by decide⟩) (atomSpan ⟨10021,by decide⟩) (atomLeft ⟨10021,by decide⟩) (atomRight ⟨10021,by decide⟩) := by
  have hs : atomSpan ⟨10021,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10021,by decide⟩ = (⟨30937773167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10021,by decide⟩ = (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10021_0_0j0
  · exact n10021_0_0j1
  · exact n10021_0_0j2
  · exact n10021_0_0j3
  · exact n10021_0_0j4
  · exact n10021_0_0j5
  · exact n10021_0_0j6
  · exact n10021_0_0j7
  · exact n10021_0_0j8
  · exact n10021_0_0j9
  · exact n10021_0_0j10
private theorem n10022_0_0j0 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t0
private theorem n10022_0_0j1 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t1
private theorem n10022_0_0j2 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t2
private theorem n10022_0_0j3 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t3
private theorem n10022_0_0j5 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t5
private theorem n10022_0_0j6 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10022_0_0v (fun _ => activeSpan136) n10022_0_0t6
private theorem n10022_0_0j7 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t7
private theorem n10022_0_0j8 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t8
private theorem n10022_0_0j9 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10022_0_0v (by simp) n10022_0_0t9
private theorem n10022_0_0j4 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10022_valid endpointValue10023_valid endpointPass10022_4
private theorem n10022_0_0j10 : SpanFeatureComponent (atomOwner ⟨10022,by decide⟩) 136 (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10022_valid endpointValue10023_valid endpointPass10022_10
theorem atomReplay10022 : Numerics.SpanFeatureBounds (atomOwner ⟨10022,by decide⟩) (atomSpan ⟨10022,by decide⟩) (atomLeft ⟨10022,by decide⟩) (atomRight ⟨10022,by decide⟩) := by
  have hs : atomSpan ⟨10022,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10022,by decide⟩ = (⟨3867276023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10022,by decide⟩ = (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10022_0_0j0
  · exact n10022_0_0j1
  · exact n10022_0_0j2
  · exact n10022_0_0j3
  · exact n10022_0_0j4
  · exact n10022_0_0j5
  · exact n10022_0_0j6
  · exact n10022_0_0j7
  · exact n10022_0_0j8
  · exact n10022_0_0j9
  · exact n10022_0_0j10
private theorem n10023_0_0j0 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t0
private theorem n10023_0_0j1 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t1
private theorem n10023_0_0j2 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t2
private theorem n10023_0_0j3 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t3
private theorem n10023_0_0j5 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t5
private theorem n10023_0_0j6 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10023_0_0v (fun _ => activeSpan136) n10023_0_0t6
private theorem n10023_0_0j7 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t7
private theorem n10023_0_0j8 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t8
private theorem n10023_0_0j9 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10023_0_0v (by simp) n10023_0_0t9
private theorem n10023_0_0j4 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10023_valid endpointValue10024_valid endpointPass10023_4
private theorem n10023_0_0j10 : SpanFeatureComponent (atomOwner ⟨10023,by decide⟩) 136 (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) (⟨483423083,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10023_valid endpointValue10024_valid endpointPass10023_10
theorem atomReplay10023 : Numerics.SpanFeatureBounds (atomOwner ⟨10023,by decide⟩) (atomSpan ⟨10023,by decide⟩) (atomLeft ⟨10023,by decide⟩) (atomRight ⟨10023,by decide⟩) := by
  have hs : atomSpan ⟨10023,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10023,by decide⟩ = (⟨1145875663,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10023,by decide⟩ = (⟨483423083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10023_0_0j0
  · exact n10023_0_0j1
  · exact n10023_0_0j2
  · exact n10023_0_0j3
  · exact n10023_0_0j4
  · exact n10023_0_0j5
  · exact n10023_0_0j6
  · exact n10023_0_0j7
  · exact n10023_0_0j8
  · exact n10023_0_0j9
  · exact n10023_0_0j10
private theorem n10024_0_0j0 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t0
private theorem n10024_0_0j1 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t1
private theorem n10024_0_0j2 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t2
private theorem n10024_0_0j3 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t3
private theorem n10024_0_0j5 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t5
private theorem n10024_0_0j6 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10024_0_0v (fun _ => activeSpan136) n10024_0_0t6
private theorem n10024_0_0j7 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t7
private theorem n10024_0_0j8 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t8
private theorem n10024_0_0j9 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10024_0_0v (by simp) n10024_0_0t9
private theorem n10024_0_0j4 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10024_valid endpointValue10025_valid endpointPass10024_4
private theorem n10024_0_0j10 : SpanFeatureComponent (atomOwner ⟨10024,by decide⟩) 136 (⟨483423083,707788800,by decide,by decide⟩ : ℚ) (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10024_valid endpointValue10025_valid endpointPass10024_10
theorem atomReplay10024 : Numerics.SpanFeatureBounds (atomOwner ⟨10024,by decide⟩) (atomSpan ⟨10024,by decide⟩) (atomLeft ⟨10024,by decide⟩) (atomRight ⟨10024,by decide⟩) := by
  have hs : atomSpan ⟨10024,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10024,by decide⟩ = (⟨483423083,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10024,by decide⟩ = (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10024_0_0j0
  · exact n10024_0_0j1
  · exact n10024_0_0j2
  · exact n10024_0_0j3
  · exact n10024_0_0j4
  · exact n10024_0_0j5
  · exact n10024_0_0j6
  · exact n10024_0_0j7
  · exact n10024_0_0j8
  · exact n10024_0_0j9
  · exact n10024_0_0j10
private theorem n10025_0_0j0 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t0
private theorem n10025_0_0j1 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t1
private theorem n10025_0_0j2 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t2
private theorem n10025_0_0j3 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t3
private theorem n10025_0_0j5 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t5
private theorem n10025_0_0j6 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10025_0_0v (fun _ => activeSpan136) n10025_0_0t6
private theorem n10025_0_0j7 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t7
private theorem n10025_0_0j8 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t8
private theorem n10025_0_0j9 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10025_0_0v (by simp) n10025_0_0t9
private theorem n10025_0_0j4 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10025_valid endpointValue10026_valid endpointPass10025_4
private theorem n10025_0_0j10 : SpanFeatureComponent (atomOwner ⟨10025,by decide⟩) 136 (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) (⟨143240487,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10025_valid endpointValue10026_valid endpointPass10025_10
theorem atomReplay10025 : Numerics.SpanFeatureBounds (atomOwner ⟨10025,by decide⟩) (atomSpan ⟨10025,by decide⟩) (atomLeft ⟨10025,by decide⟩) (atomRight ⟨10025,by decide⟩) := by
  have hs : atomSpan ⟨10025,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10025,by decide⟩ = (⟨30939511411,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10025,by decide⟩ = (⟨143240487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10025_0_0j0
  · exact n10025_0_0j1
  · exact n10025_0_0j2
  · exact n10025_0_0j3
  · exact n10025_0_0j4
  · exact n10025_0_0j5
  · exact n10025_0_0j6
  · exact n10025_0_0j7
  · exact n10025_0_0j8
  · exact n10025_0_0j9
  · exact n10025_0_0j10
private theorem n10026_0_0j0 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t0
private theorem n10026_0_0j1 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t1
private theorem n10026_0_0j2 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t2
private theorem n10026_0_0j3 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t3
private theorem n10026_0_0j5 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t5
private theorem n10026_0_0j6 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10026_0_0v (fun _ => activeSpan136) n10026_0_0t6
private theorem n10026_0_0j7 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t7
private theorem n10026_0_0j8 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t8
private theorem n10026_0_0j9 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10026_0_0v (by simp) n10026_0_0t9
private theorem n10026_0_0j4 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10026_valid endpointValue10027_valid endpointPass10026_4
private theorem n10026_0_0j10 : SpanFeatureComponent (atomOwner ⟨10026,by decide⟩) 136 (⟨143240487,209715200,by decide,by decide⟩ : ℚ) (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10026_valid endpointValue10027_valid endpointPass10026_10
theorem atomReplay10026 : Numerics.SpanFeatureBounds (atomOwner ⟨10026,by decide⟩) (atomSpan ⟨10026,by decide⟩) (atomLeft ⟨10026,by decide⟩) (atomRight ⟨10026,by decide⟩) := by
  have hs : atomSpan ⟨10026,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10026,by decide⟩ = (⟨143240487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10026,by decide⟩ = (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10026_0_0j0
  · exact n10026_0_0j1
  · exact n10026_0_0j2
  · exact n10026_0_0j3
  · exact n10026_0_0j4
  · exact n10026_0_0j5
  · exact n10026_0_0j6
  · exact n10026_0_0j7
  · exact n10026_0_0j8
  · exact n10026_0_0j9
  · exact n10026_0_0j10
private theorem n10027_0_0j0 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t0
private theorem n10027_0_0j1 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t1
private theorem n10027_0_0j2 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t2
private theorem n10027_0_0j3 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t3
private theorem n10027_0_0j5 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t5
private theorem n10027_0_0j6 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10027_0_0v (fun _ => activeSpan136) n10027_0_0t6
private theorem n10027_0_0j7 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t7
private theorem n10027_0_0j8 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t8
private theorem n10027_0_0j9 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10027_0_0v (by simp) n10027_0_0t9
private theorem n10027_0_0j4 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10027_valid endpointValue10028_valid endpointPass10027_4
private theorem n10027_0_0j10 : SpanFeatureComponent (atomOwner ⟨10027,by decide⟩) 136 (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) (⟨60431273,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10027_valid endpointValue10028_valid endpointPass10027_10
theorem atomReplay10027 : Numerics.SpanFeatureBounds (atomOwner ⟨10027,by decide⟩) (atomSpan ⟨10027,by decide⟩) (atomLeft ⟨10027,by decide⟩) (atomRight ⟨10027,by decide⟩) := by
  have hs : atomSpan ⟨10027,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10027,by decide⟩ = (⟨30940378649,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10027,by decide⟩ = (⟨60431273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10027_0_0j0
  · exact n10027_0_0j1
  · exact n10027_0_0j2
  · exact n10027_0_0j3
  · exact n10027_0_0j4
  · exact n10027_0_0j5
  · exact n10027_0_0j6
  · exact n10027_0_0j7
  · exact n10027_0_0j8
  · exact n10027_0_0j9
  · exact n10027_0_0j10
private theorem n10028_0_0j0 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t0
private theorem n10028_0_0j1 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t1
private theorem n10028_0_0j2 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t2
private theorem n10028_0_0j3 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t3
private theorem n10028_0_0j5 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t5
private theorem n10028_0_0j6 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10028_0_0v (fun _ => activeSpan136) n10028_0_0t6
private theorem n10028_0_0j7 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t7
private theorem n10028_0_0j8 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t8
private theorem n10028_0_0j9 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10028_0_0v (by simp) n10028_0_0t9
private theorem n10028_0_0j4 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10028_valid endpointValue10029_valid endpointPass10028_4
private theorem n10028_0_0j10 : SpanFeatureComponent (atomOwner ⟨10028,by decide⟩) 136 (⟨60431273,88473600,by decide,by decide⟩ : ℚ) (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10028_valid endpointValue10029_valid endpointPass10028_10
theorem atomReplay10028 : Numerics.SpanFeatureBounds (atomOwner ⟨10028,by decide⟩) (atomSpan ⟨10028,by decide⟩) (atomLeft ⟨10028,by decide⟩) (atomRight ⟨10028,by decide⟩) := by
  have hs : atomSpan ⟨10028,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10028,by decide⟩ = (⟨60431273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10028,by decide⟩ = (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10028_0_0j0
  · exact n10028_0_0j1
  · exact n10028_0_0j2
  · exact n10028_0_0j3
  · exact n10028_0_0j4
  · exact n10028_0_0j5
  · exact n10028_0_0j6
  · exact n10028_0_0j7
  · exact n10028_0_0j8
  · exact n10028_0_0j9
  · exact n10028_0_0j10
private theorem n10029_0_0j0 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t0
private theorem n10029_0_0j1 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t1
private theorem n10029_0_0j2 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t2
private theorem n10029_0_0j3 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t3
private theorem n10029_0_0j5 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t5
private theorem n10029_0_0j6 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10029_0_0v (fun _ => activeSpan136) n10029_0_0t6
private theorem n10029_0_0j7 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t7
private theorem n10029_0_0j8 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t8
private theorem n10029_0_0j9 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10029_0_0v (by simp) n10029_0_0t9
private theorem n10029_0_0j4 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10029_valid endpointValue10030_valid endpointPass10029_4
private theorem n10029_0_0j10 : SpanFeatureComponent (atomOwner ⟨10029,by decide⟩) 136 (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10029_valid endpointValue10030_valid endpointPass10029_10
theorem atomReplay10029 : Numerics.SpanFeatureBounds (atomOwner ⟨10029,by decide⟩) (atomSpan ⟨10029,by decide⟩) (atomLeft ⟨10029,by decide⟩) (atomRight ⟨10029,by decide⟩) := by
  have hs : atomSpan ⟨10029,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10029,by decide⟩ = (⟨1145972021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10029,by decide⟩ = (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10029_0_0j0
  · exact n10029_0_0j1
  · exact n10029_0_0j2
  · exact n10029_0_0j3
  · exact n10029_0_0j4
  · exact n10029_0_0j5
  · exact n10029_0_0j6
  · exact n10029_0_0j7
  · exact n10029_0_0j8
  · exact n10029_0_0j9
  · exact n10029_0_0j10
private theorem n10030_0_0j0 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t0
private theorem n10030_0_0j1 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t1
private theorem n10030_0_0j2 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t2
private theorem n10030_0_0j3 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t3
private theorem n10030_0_0j5 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t5
private theorem n10030_0_0j6 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10030_0_0v (fun _ => activeSpan136) n10030_0_0t6
private theorem n10030_0_0j7 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t7
private theorem n10030_0_0j8 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t8
private theorem n10030_0_0j9 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10030_0_0v (by simp) n10030_0_0t9
private theorem n10030_0_0j4 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10030_valid endpointValue10031_valid endpointPass10030_4
private theorem n10030_0_0j10 : SpanFeatureComponent (atomOwner ⟨10030,by decide⟩) 136 (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10030_valid endpointValue10031_valid endpointPass10030_10
theorem atomReplay10030 : Numerics.SpanFeatureBounds (atomOwner ⟨10030,by decide⟩) (atomSpan ⟨10030,by decide⟩) (atomLeft ⟨10030,by decide⟩) (atomRight ⟨10030,by decide⟩) := by
  have hs : atomSpan ⟨10030,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10030,by decide⟩ = (⟨3867709627,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10030,by decide⟩ = (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10030_0_0j0
  · exact n10030_0_0j1
  · exact n10030_0_0j2
  · exact n10030_0_0j3
  · exact n10030_0_0j4
  · exact n10030_0_0j5
  · exact n10030_0_0j6
  · exact n10030_0_0j7
  · exact n10030_0_0j8
  · exact n10030_0_0j9
  · exact n10030_0_0j10
private theorem n10031_0_0j0 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t0
private theorem n10031_0_0j1 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t1
private theorem n10031_0_0j2 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t2
private theorem n10031_0_0j3 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t3
private theorem n10031_0_0j5 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t5
private theorem n10031_0_0j6 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10031_0_0v (fun _ => activeSpan136) n10031_0_0t6
private theorem n10031_0_0j7 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t7
private theorem n10031_0_0j8 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t8
private theorem n10031_0_0j9 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10031_0_0v (by simp) n10031_0_0t9
private theorem n10031_0_0j4 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10031_valid endpointValue10032_valid endpointPass10031_4
private theorem n10031_0_0j10 : SpanFeatureComponent (atomOwner ⟨10031,by decide⟩) 136 (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) (⟨17906563,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10031_valid endpointValue10032_valid endpointPass10031_10
theorem atomReplay10031 : Numerics.SpanFeatureBounds (atomOwner ⟨10031,by decide⟩) (atomSpan ⟨10031,by decide⟩) (atomLeft ⟨10031,by decide⟩) (atomRight ⟨10031,by decide⟩) := by
  have hs : atomSpan ⟨10031,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10031,by decide⟩ = (⟨30942109117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10031,by decide⟩ = (⟨17906563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10031_0_0j0
  · exact n10031_0_0j1
  · exact n10031_0_0j2
  · exact n10031_0_0j3
  · exact n10031_0_0j4
  · exact n10031_0_0j5
  · exact n10031_0_0j6
  · exact n10031_0_0j7
  · exact n10031_0_0j8
  · exact n10031_0_0j9
  · exact n10031_0_0j10
private theorem n10032_0_0j0 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t0
private theorem n10032_0_0j1 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t1
private theorem n10032_0_0j2 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t2
private theorem n10032_0_0j3 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t3
private theorem n10032_0_0j5 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t5
private theorem n10032_0_0j6 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10032_0_0v (fun _ => activeSpan136) n10032_0_0t6
private theorem n10032_0_0j7 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t7
private theorem n10032_0_0j8 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t8
private theorem n10032_0_0j9 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10032_0_0v (by simp) n10032_0_0t9
private theorem n10032_0_0j4 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10032_valid endpointValue10033_valid endpointPass10032_4
private theorem n10032_0_0j10 : SpanFeatureComponent (atomOwner ⟨10032,by decide⟩) 136 (⟨17906563,26214400,by decide,by decide⟩ : ℚ) (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10032_valid endpointValue10033_valid endpointPass10032_10
theorem atomReplay10032 : Numerics.SpanFeatureBounds (atomOwner ⟨10032,by decide⟩) (atomSpan ⟨10032,by decide⟩) (atomLeft ⟨10032,by decide⟩) (atomRight ⟨10032,by decide⟩) := by
  have hs : atomSpan ⟨10032,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10032,by decide⟩ = (⟨17906563,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10032,by decide⟩ = (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10032_0_0j0
  · exact n10032_0_0j1
  · exact n10032_0_0j2
  · exact n10032_0_0j3
  · exact n10032_0_0j4
  · exact n10032_0_0j5
  · exact n10032_0_0j6
  · exact n10032_0_0j7
  · exact n10032_0_0j8
  · exact n10032_0_0j9
  · exact n10032_0_0j10
private theorem n10033_0_0j0 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t0
private theorem n10033_0_0j1 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t1
private theorem n10033_0_0j2 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t2
private theorem n10033_0_0j3 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t3
private theorem n10033_0_0j5 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t5
private theorem n10033_0_0j6 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10033_0_0v (fun _ => activeSpan136) n10033_0_0t6
private theorem n10033_0_0j7 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t7
private theorem n10033_0_0j8 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t8
private theorem n10033_0_0j9 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10033_0_0v (by simp) n10033_0_0t9
private theorem n10033_0_0j4 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10033_valid endpointValue10034_valid endpointPass10033_4
private theorem n10033_0_0j10 : SpanFeatureComponent (atomOwner ⟨10033,by decide⟩) 136 (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10033_valid endpointValue10034_valid endpointPass10033_10
theorem atomReplay10033 : Numerics.SpanFeatureBounds (atomOwner ⟨10033,by decide⟩) (atomSpan ⟨10033,by decide⟩) (atomLeft ⟨10033,by decide⟩) (atomRight ⟨10033,by decide⟩) := by
  have hs : atomSpan ⟨10033,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10033,by decide⟩ = (⟨30942972251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10033,by decide⟩ = (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10033_0_0j0
  · exact n10033_0_0j1
  · exact n10033_0_0j2
  · exact n10033_0_0j3
  · exact n10033_0_0j4
  · exact n10033_0_0j5
  · exact n10033_0_0j6
  · exact n10033_0_0j7
  · exact n10033_0_0j8
  · exact n10033_0_0j9
  · exact n10033_0_0j10
private theorem n10034_0_0j0 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t0
private theorem n10034_0_0j1 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t1
private theorem n10034_0_0j2 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t2
private theorem n10034_0_0j3 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t3
private theorem n10034_0_0j5 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t5
private theorem n10034_0_0j6 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10034_0_0v (fun _ => activeSpan136) n10034_0_0t6
private theorem n10034_0_0j7 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t7
private theorem n10034_0_0j8 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t8
private theorem n10034_0_0j9 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10034_0_0v (by simp) n10034_0_0t9
private theorem n10034_0_0j4 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10034_valid endpointValue10035_valid endpointPass10034_4
private theorem n10034_0_0j10 : SpanFeatureComponent (atomOwner ⟨10034,by decide⟩) 136 (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10034_valid endpointValue10035_valid endpointPass10034_10
theorem atomReplay10034 : Numerics.SpanFeatureBounds (atomOwner ⟨10034,by decide⟩) (atomSpan ⟨10034,by decide⟩) (atomLeft ⟨10034,by decide⟩) (atomRight ⟨10034,by decide⟩) := by
  have hs : atomSpan ⟨10034,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10034,by decide⟩ = (⟨3867925409,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10034,by decide⟩ = (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10034_0_0j0
  · exact n10034_0_0j1
  · exact n10034_0_0j2
  · exact n10034_0_0j3
  · exact n10034_0_0j4
  · exact n10034_0_0j5
  · exact n10034_0_0j6
  · exact n10034_0_0j7
  · exact n10034_0_0j8
  · exact n10034_0_0j9
  · exact n10034_0_0j10
private theorem n10035_0_0j0 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t0
private theorem n10035_0_0j1 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t1
private theorem n10035_0_0j2 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t2
private theorem n10035_0_0j3 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t3
private theorem n10035_0_0j5 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t5
private theorem n10035_0_0j6 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10035_0_0v (fun _ => activeSpan136) n10035_0_0t6
private theorem n10035_0_0j7 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t7
private theorem n10035_0_0j8 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t8
private theorem n10035_0_0j9 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10035_0_0v (by simp) n10035_0_0t9
private theorem n10035_0_0j4 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10035_valid endpointValue10036_valid endpointPass10035_4
private theorem n10035_0_0j10 : SpanFeatureComponent (atomOwner ⟨10035,by decide⟩) 136 (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) (⟨118043,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10035_valid endpointValue10036_valid endpointPass10035_10
theorem atomReplay10035 : Numerics.SpanFeatureBounds (atomOwner ⟨10035,by decide⟩) (atomSpan ⟨10035,by decide⟩) (atomLeft ⟨10035,by decide⟩) (atomRight ⟨10035,by decide⟩) := by
  have hs : atomSpan ⟨10035,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10035,by decide⟩ = (⟨1146067923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10035,by decide⟩ = (⟨118043,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10035_0_0j0
  · exact n10035_0_0j1
  · exact n10035_0_0j2
  · exact n10035_0_0j3
  · exact n10035_0_0j4
  · exact n10035_0_0j5
  · exact n10035_0_0j6
  · exact n10035_0_0j7
  · exact n10035_0_0j8
  · exact n10035_0_0j9
  · exact n10035_0_0j10
private theorem n10036_0_0j0 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t0
private theorem n10036_0_0j1 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t1
private theorem n10036_0_0j2 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t2
private theorem n10036_0_0j3 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t3
private theorem n10036_0_0j5 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t5
private theorem n10036_0_0j6 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10036_0_0v (fun _ => activeSpan136) n10036_0_0t6
private theorem n10036_0_0j7 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t7
private theorem n10036_0_0j8 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t8
private theorem n10036_0_0j9 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10036_0_0v (by simp) n10036_0_0t9
private theorem n10036_0_0j4 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10036_valid endpointValue10037_valid endpointPass10036_4
private theorem n10036_0_0j10 : SpanFeatureComponent (atomOwner ⟨10036,by decide⟩) 136 (⟨118043,172800,by decide,by decide⟩ : ℚ) (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10036_valid endpointValue10037_valid endpointPass10036_10
theorem atomReplay10036 : Numerics.SpanFeatureBounds (atomOwner ⟨10036,by decide⟩) (atomSpan ⟨10036,by decide⟩) (atomLeft ⟨10036,by decide⟩) (atomRight ⟨10036,by decide⟩) := by
  have hs : atomSpan ⟨10036,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10036,by decide⟩ = (⟨118043,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10036,by decide⟩ = (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10036_0_0j0
  · exact n10036_0_0j1
  · exact n10036_0_0j2
  · exact n10036_0_0j3
  · exact n10036_0_0j4
  · exact n10036_0_0j5
  · exact n10036_0_0j6
  · exact n10036_0_0j7
  · exact n10036_0_0j8
  · exact n10036_0_0j9
  · exact n10036_0_0j10
private theorem n10037_0_0j0 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t0
private theorem n10037_0_0j1 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t1
private theorem n10037_0_0j2 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t2
private theorem n10037_0_0j3 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t3
private theorem n10037_0_0j5 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t5
private theorem n10037_0_0j6 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10037_0_0v (fun _ => activeSpan136) n10037_0_0t6
private theorem n10037_0_0j7 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t7
private theorem n10037_0_0j8 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t8
private theorem n10037_0_0j9 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10037_0_0v (by simp) n10037_0_0t9
private theorem n10037_0_0j4 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10037_valid endpointValue10038_valid endpointPass10037_4
private theorem n10037_0_0j10 : SpanFeatureComponent (atomOwner ⟨10037,by decide⟩) 136 (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) (⟨143264461,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10037_valid endpointValue10038_valid endpointPass10037_10
theorem atomReplay10037 : Numerics.SpanFeatureBounds (atomOwner ⟨10037,by decide⟩) (atomSpan ⟨10037,by decide⟩) (atomLeft ⟨10037,by decide⟩) (atomRight ⟨10037,by decide⟩) := by
  have hs : atomSpan ⟨10037,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10037,by decide⟩ = (⟨30944694079,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10037,by decide⟩ = (⟨143264461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10037_0_0j0
  · exact n10037_0_0j1
  · exact n10037_0_0j2
  · exact n10037_0_0j3
  · exact n10037_0_0j4
  · exact n10037_0_0j5
  · exact n10037_0_0j6
  · exact n10037_0_0j7
  · exact n10037_0_0j8
  · exact n10037_0_0j9
  · exact n10037_0_0j10
private theorem n10038_0_0j0 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t0
private theorem n10038_0_0j1 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t1
private theorem n10038_0_0j2 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t2
private theorem n10038_0_0j3 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t3
private theorem n10038_0_0j5 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t5
private theorem n10038_0_0j6 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10038_0_0v (fun _ => activeSpan136) n10038_0_0t6
private theorem n10038_0_0j7 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t7
private theorem n10038_0_0j8 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t8
private theorem n10038_0_0j9 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10038_0_0v (by simp) n10038_0_0t9
private theorem n10038_0_0j4 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10038_valid endpointValue10039_valid endpointPass10038_4
private theorem n10038_0_0j10 : SpanFeatureComponent (atomOwner ⟨10038,by decide⟩) 136 (⟨143264461,209715200,by decide,by decide⟩ : ℚ) (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10038_valid endpointValue10039_valid endpointPass10038_10
theorem atomReplay10038 : Numerics.SpanFeatureBounds (atomOwner ⟨10038,by decide⟩) (atomSpan ⟨10038,by decide⟩) (atomLeft ⟨10038,by decide⟩) (atomRight ⟨10038,by decide⟩) := by
  have hs : atomSpan ⟨10038,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10038,by decide⟩ = (⟨143264461,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10038,by decide⟩ = (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10038_0_0j0
  · exact n10038_0_0j1
  · exact n10038_0_0j2
  · exact n10038_0_0j3
  · exact n10038_0_0j4
  · exact n10038_0_0j5
  · exact n10038_0_0j6
  · exact n10038_0_0j7
  · exact n10038_0_0j8
  · exact n10038_0_0j9
  · exact n10038_0_0j10
private theorem n10039_0_0j0 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t0
private theorem n10039_0_0j1 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t1
private theorem n10039_0_0j2 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t2
private theorem n10039_0_0j3 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t3
private theorem n10039_0_0j5 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t5
private theorem n10039_0_0j6 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10039_0_0v (fun _ => activeSpan136) n10039_0_0t6
private theorem n10039_0_0j7 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t7
private theorem n10039_0_0j8 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t8
private theorem n10039_0_0j9 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10039_0_0v (by simp) n10039_0_0t9
private theorem n10039_0_0j4 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10039_valid endpointValue10040_valid endpointPass10039_4
private theorem n10039_0_0j10 : SpanFeatureComponent (atomOwner ⟨10039,by decide⟩) 136 (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) (⟨483530959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10039_valid endpointValue10040_valid endpointPass10039_10
theorem atomReplay10039 : Numerics.SpanFeatureBounds (atomOwner ⟨10039,by decide⟩) (atomSpan ⟨10039,by decide⟩) (atomLeft ⟨10039,by decide⟩) (atomRight ⟨10039,by decide⟩) := by
  have hs : atomSpan ⟨10039,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10039,by decide⟩ = (⟨30945552677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10039,by decide⟩ = (⟨483530959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10039_0_0j0
  · exact n10039_0_0j1
  · exact n10039_0_0j2
  · exact n10039_0_0j3
  · exact n10039_0_0j4
  · exact n10039_0_0j5
  · exact n10039_0_0j6
  · exact n10039_0_0j7
  · exact n10039_0_0j8
  · exact n10039_0_0j9
  · exact n10039_0_0j10
private theorem n10040_0_0j0 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t0
private theorem n10040_0_0j1 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t1
private theorem n10040_0_0j2 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t2
private theorem n10040_0_0j3 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t3
private theorem n10040_0_0j5 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t5
private theorem n10040_0_0j6 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10040_0_0v (fun _ => activeSpan136) n10040_0_0t6
private theorem n10040_0_0j7 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t7
private theorem n10040_0_0j8 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t8
private theorem n10040_0_0j9 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10040_0_0v (by simp) n10040_0_0t9
private theorem n10040_0_0j4 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10040_valid endpointValue10041_valid endpointPass10040_4
private theorem n10040_0_0j10 : SpanFeatureComponent (atomOwner ⟨10040,by decide⟩) 136 (⟨483530959,707788800,by decide,by decide⟩ : ℚ) (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10040_valid endpointValue10041_valid endpointPass10040_10
theorem atomReplay10040 : Numerics.SpanFeatureBounds (atomOwner ⟨10040,by decide⟩) (atomSpan ⟨10040,by decide⟩) (atomLeft ⟨10040,by decide⟩) (atomRight ⟨10040,by decide⟩) := by
  have hs : atomSpan ⟨10040,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10040,by decide⟩ = (⟨483530959,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10040,by decide⟩ = (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10040_0_0j0
  · exact n10040_0_0j1
  · exact n10040_0_0j2
  · exact n10040_0_0j3
  · exact n10040_0_0j4
  · exact n10040_0_0j5
  · exact n10040_0_0j6
  · exact n10040_0_0j7
  · exact n10040_0_0j8
  · exact n10040_0_0j9
  · exact n10040_0_0j10
private theorem n10041_0_0j0 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t0
private theorem n10041_0_0j1 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t1
private theorem n10041_0_0j2 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t2
private theorem n10041_0_0j3 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t3
private theorem n10041_0_0j5 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t5
private theorem n10041_0_0j6 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10041_0_0v (fun _ => activeSpan136) n10041_0_0t6
private theorem n10041_0_0j7 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t7
private theorem n10041_0_0j8 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t8
private theorem n10041_0_0j9 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10041_0_0v (by simp) n10041_0_0t9
private theorem n10041_0_0j4 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10041_valid endpointValue10042_valid endpointPass10041_4
private theorem n10041_0_0j10 : SpanFeatureComponent (atomOwner ⟨10041,by decide⟩) 136 (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10041_valid endpointValue10042_valid endpointPass10041_10
theorem atomReplay10041 : Numerics.SpanFeatureBounds (atomOwner ⟨10041,by decide⟩) (atomSpan ⟨10041,by decide⟩) (atomLeft ⟨10041,by decide⟩) (atomRight ⟨10041,by decide⟩) := by
  have hs : atomSpan ⟨10041,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10041,by decide⟩ = (⟨1146163321,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10041,by decide⟩ = (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10041_0_0j0
  · exact n10041_0_0j1
  · exact n10041_0_0j2
  · exact n10041_0_0j3
  · exact n10041_0_0j4
  · exact n10041_0_0j5
  · exact n10041_0_0j6
  · exact n10041_0_0j7
  · exact n10041_0_0j8
  · exact n10041_0_0j9
  · exact n10041_0_0j10
private theorem n10042_0_0j0 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t0
private theorem n10042_0_0j1 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t1
private theorem n10042_0_0j2 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t2
private theorem n10042_0_0j3 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t3
private theorem n10042_0_0j5 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t5
private theorem n10042_0_0j6 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10042_0_0v (fun _ => activeSpan136) n10042_0_0t6
private theorem n10042_0_0j7 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t7
private theorem n10042_0_0j8 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t8
private theorem n10042_0_0j9 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10042_0_0v (by simp) n10042_0_0t9
private theorem n10042_0_0j4 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10042_valid endpointValue10043_valid endpointPass10042_4
private theorem n10042_0_0j10 : SpanFeatureComponent (atomOwner ⟨10042,by decide⟩) 136 (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10042_valid endpointValue10043_valid endpointPass10042_10
theorem atomReplay10042 : Numerics.SpanFeatureBounds (atomOwner ⟨10042,by decide⟩) (atomSpan ⟨10042,by decide⟩) (atomLeft ⟨10042,by decide⟩) (atomRight ⟨10042,by decide⟩) := by
  have hs : atomSpan ⟨10042,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10042,by decide⟩ = (⟨3868354693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10042,by decide⟩ = (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10042_0_0j0
  · exact n10042_0_0j1
  · exact n10042_0_0j2
  · exact n10042_0_0j3
  · exact n10042_0_0j4
  · exact n10042_0_0j5
  · exact n10042_0_0j6
  · exact n10042_0_0j7
  · exact n10042_0_0j8
  · exact n10042_0_0j9
  · exact n10042_0_0j10
private theorem n10043_0_0j0 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t0
private theorem n10043_0_0j1 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t1
private theorem n10043_0_0j2 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t2
private theorem n10043_0_0j3 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t3
private theorem n10043_0_0j5 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t5
private theorem n10043_0_0j6 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10043_0_0v (fun _ => activeSpan136) n10043_0_0t6
private theorem n10043_0_0j7 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t7
private theorem n10043_0_0j8 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t8
private theorem n10043_0_0j9 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10043_0_0v (by simp) n10043_0_0t9
private theorem n10043_0_0j4 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10043_valid endpointValue10044_valid endpointPass10043_4
private theorem n10043_0_0j10 : SpanFeatureComponent (atomOwner ⟨10043,by decide⟩) 136 (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) (⟨2238693,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10043_valid endpointValue10044_valid endpointPass10043_10
theorem atomReplay10043 : Numerics.SpanFeatureBounds (atomOwner ⟨10043,by decide⟩) (atomSpan ⟨10043,by decide⟩) (atomLeft ⟨10043,by decide⟩) (atomRight ⟨10043,by decide⟩) := by
  have hs : atomSpan ⟨10043,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10043,by decide⟩ = (⟨30947265001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10043,by decide⟩ = (⟨2238693,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10043_0_0j0
  · exact n10043_0_0j1
  · exact n10043_0_0j2
  · exact n10043_0_0j3
  · exact n10043_0_0j4
  · exact n10043_0_0j5
  · exact n10043_0_0j6
  · exact n10043_0_0j7
  · exact n10043_0_0j8
  · exact n10043_0_0j9
  · exact n10043_0_0j10
private theorem n10044_0_0j0 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t0
private theorem n10044_0_0j1 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t1
private theorem n10044_0_0j2 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t2
private theorem n10044_0_0j3 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t3
private theorem n10044_0_0j5 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t5
private theorem n10044_0_0j6 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10044_0_0v (fun _ => activeSpan136) n10044_0_0t6
private theorem n10044_0_0j7 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t7
private theorem n10044_0_0j8 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t8
private theorem n10044_0_0j9 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10044_0_0v (by simp) n10044_0_0t9
private theorem n10044_0_0j4 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10044_valid endpointValue10045_valid endpointPass10044_4
private theorem n10044_0_0j10 : SpanFeatureComponent (atomOwner ⟨10044,by decide⟩) 136 (⟨2238693,3276800,by decide,by decide⟩ : ℚ) (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10044_valid endpointValue10045_valid endpointPass10044_10
theorem atomReplay10044 : Numerics.SpanFeatureBounds (atomOwner ⟨10044,by decide⟩) (atomSpan ⟨10044,by decide⟩) (atomLeft ⟨10044,by decide⟩) (atomRight ⟨10044,by decide⟩) := by
  have hs : atomSpan ⟨10044,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10044,by decide⟩ = (⟨2238693,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10044,by decide⟩ = (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10044_0_0j0
  · exact n10044_0_0j1
  · exact n10044_0_0j2
  · exact n10044_0_0j3
  · exact n10044_0_0j4
  · exact n10044_0_0j5
  · exact n10044_0_0j6
  · exact n10044_0_0j7
  · exact n10044_0_0j8
  · exact n10044_0_0j9
  · exact n10044_0_0j10
private theorem n10045_0_0j0 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t0
private theorem n10045_0_0j1 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t1
private theorem n10045_0_0j2 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t2
private theorem n10045_0_0j3 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t3
private theorem n10045_0_0j5 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t5
private theorem n10045_0_0j6 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10045_0_0v (fun _ => activeSpan136) n10045_0_0t6
private theorem n10045_0_0j7 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t7
private theorem n10045_0_0j8 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t8
private theorem n10045_0_0j9 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10045_0_0v (by simp) n10045_0_0t9
private theorem n10045_0_0j4 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10045_valid endpointValue10046_valid endpointPass10045_4
private theorem n10045_0_0j10 : SpanFeatureComponent (atomOwner ⟨10045,by decide⟩) 136 (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10045_valid endpointValue10046_valid endpointPass10045_10
theorem atomReplay10045 : Numerics.SpanFeatureBounds (atomOwner ⟨10045,by decide⟩) (atomSpan ⟨10045,by decide⟩) (atomLeft ⟨10045,by decide⟩) (atomRight ⟨10045,by decide⟩) := by
  have hs : atomSpan ⟨10045,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10045,by decide⟩ = (⟨30948118631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10045,by decide⟩ = (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10045_0_0j0
  · exact n10045_0_0j1
  · exact n10045_0_0j2
  · exact n10045_0_0j3
  · exact n10045_0_0j4
  · exact n10045_0_0j5
  · exact n10045_0_0j6
  · exact n10045_0_0j7
  · exact n10045_0_0j8
  · exact n10045_0_0j9
  · exact n10045_0_0j10
private theorem n10046_0_0j0 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t0
private theorem n10046_0_0j1 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t1
private theorem n10046_0_0j2 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t2
private theorem n10046_0_0j3 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t3
private theorem n10046_0_0j5 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t5
private theorem n10046_0_0j6 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10046_0_0v (fun _ => activeSpan136) n10046_0_0t6
private theorem n10046_0_0j7 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t7
private theorem n10046_0_0j8 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t8
private theorem n10046_0_0j9 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10046_0_0v (by simp) n10046_0_0t9
private theorem n10046_0_0j4 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10046_valid endpointValue10047_valid endpointPass10046_4
private theorem n10046_0_0j10 : SpanFeatureComponent (atomOwner ⟨10046,by decide⟩) 136 (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10046_valid endpointValue10047_valid endpointPass10046_10
theorem atomReplay10046 : Numerics.SpanFeatureBounds (atomOwner ⟨10046,by decide⟩) (atomSpan ⟨10046,by decide⟩) (atomLeft ⟨10046,by decide⟩) (atomRight ⟨10046,by decide⟩) := by
  have hs : atomSpan ⟨10046,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10046,by decide⟩ = (⟨3868568099,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10046,by decide⟩ = (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10046_0_0j0
  · exact n10046_0_0j1
  · exact n10046_0_0j2
  · exact n10046_0_0j3
  · exact n10046_0_0j4
  · exact n10046_0_0j5
  · exact n10046_0_0j6
  · exact n10046_0_0j7
  · exact n10046_0_0j8
  · exact n10046_0_0j9
  · exact n10046_0_0j10
private theorem n10047_0_0j0 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t0
private theorem n10047_0_0j1 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t1
private theorem n10047_0_0j2 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t2
private theorem n10047_0_0j3 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t3
private theorem n10047_0_0j5 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t5
private theorem n10047_0_0j6 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n10047_0_0v (fun _ => activeSpan136) n10047_0_0t6
private theorem n10047_0_0j7 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t7
private theorem n10047_0_0j8 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t8
private theorem n10047_0_0j9 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10047_0_0v (by simp) n10047_0_0t9
private theorem n10047_0_0j4 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10047_valid endpointValue10048_valid endpointPass10047_4
private theorem n10047_0_0j10 : SpanFeatureComponent (atomOwner ⟨10047,by decide⟩) 136 (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) (⟨483584309,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10047_valid endpointValue10048_valid endpointPass10047_10
theorem atomReplay10047 : Numerics.SpanFeatureBounds (atomOwner ⟨10047,by decide⟩) (atomSpan ⟨10047,by decide⟩) (atomLeft ⟨10047,by decide⟩) (atomRight ⟨10047,by decide⟩) := by
  have hs : atomSpan ⟨10047,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨10047,by decide⟩ = (⟨1146258167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10047,by decide⟩ = (⟨483584309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10047_0_0j0
  · exact n10047_0_0j1
  · exact n10047_0_0j2
  · exact n10047_0_0j3
  · exact n10047_0_0j4
  · exact n10047_0_0j5
  · exact n10047_0_0j6
  · exact n10047_0_0j7
  · exact n10047_0_0j8
  · exact n10047_0_0j9
  · exact n10047_0_0j10

theorem replayPart313 : CoversIndices AtomReplayed 10016 10048 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10016 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10016
  · intro h
    exact atomReplay10017
  · intro h
    exact atomReplay10018
  · intro h
    exact atomReplay10019
  · intro h
    exact atomReplay10020
  · intro h
    exact atomReplay10021
  · intro h
    exact atomReplay10022
  · intro h
    exact atomReplay10023
  · intro h
    exact atomReplay10024
  · intro h
    exact atomReplay10025
  · intro h
    exact atomReplay10026
  · intro h
    exact atomReplay10027
  · intro h
    exact atomReplay10028
  · intro h
    exact atomReplay10029
  · intro h
    exact atomReplay10030
  · intro h
    exact atomReplay10031
  · intro h
    exact atomReplay10032
  · intro h
    exact atomReplay10033
  · intro h
    exact atomReplay10034
  · intro h
    exact atomReplay10035
  · intro h
    exact atomReplay10036
  · intro h
    exact atomReplay10037
  · intro h
    exact atomReplay10038
  · intro h
    exact atomReplay10039
  · intro h
    exact atomReplay10040
  · intro h
    exact atomReplay10041
  · intro h
    exact atomReplay10042
  · intro h
    exact atomReplay10043
  · intro h
    exact atomReplay10044
  · intro h
    exact atomReplay10045
  · intro h
    exact atomReplay10046
  · intro h
    exact atomReplay10047
end Frankl.CertificateFeature
