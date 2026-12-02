import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part094
import Frankl.CertificateFeatureReplay.Part092
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3008_0_0j0 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t0
private theorem n3008_0_0j1 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t1
private theorem n3008_0_0j2 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t2
private theorem n3008_0_0j3 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t3
private theorem n3008_0_0j5 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t5
private theorem n3008_0_0j6 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3008_0_0v (fun _ => activeSpan125) n3008_0_0t6
private theorem n3008_0_0j7 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t7
private theorem n3008_0_0j8 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t8
private theorem n3008_0_0j9 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3008_0_0v (by simp) n3008_0_0t9
private theorem n3008_0_0j4 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3008_valid endpointValue3009_valid endpointPass3008_4
private theorem n3008_0_0j10 : SpanFeatureComponent (atomOwner ⟨3008,by decide⟩) 125 (⟨26216213,41943040,by decide,by decide⟩ : ℚ) (⟨442401517,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3008_valid endpointValue3009_valid endpointPass3008_10
theorem atomReplay3008 : Numerics.SpanFeatureBounds (atomOwner ⟨3008,by decide⟩) (atomSpan ⟨3008,by decide⟩) (atomLeft ⟨3008,by decide⟩) (atomRight ⟨3008,by decide⟩) := by
  have hs : atomSpan ⟨3008,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3008,by decide⟩ = (⟨26216213,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3008,by decide⟩ = (⟨442401517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3008_0_0j0
  · exact n3008_0_0j1
  · exact n3008_0_0j2
  · exact n3008_0_0j3
  · exact n3008_0_0j4
  · exact n3008_0_0j5
  · exact n3008_0_0j6
  · exact n3008_0_0j7
  · exact n3008_0_0j8
  · exact n3008_0_0j9
  · exact n3008_0_0j10
private theorem n3009_0_0j0 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t0
private theorem n3009_0_0j1 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t1
private theorem n3009_0_0j2 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t2
private theorem n3009_0_0j3 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t3
private theorem n3009_0_0j5 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t5
private theorem n3009_0_0j6 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3009_0_0v (fun _ => activeSpan125) n3009_0_0t6
private theorem n3009_0_0j7 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t7
private theorem n3009_0_0j8 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t8
private theorem n3009_0_0j9 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3009_0_0v (by simp) n3009_0_0t9
private theorem n3009_0_0j4 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3009_valid endpointValue3010_valid endpointPass3009_4
private theorem n3009_0_0j10 : SpanFeatureComponent (atomOwner ⟨3009,by decide⟩) 125 (⟨442401517,707788800,by decide,by decide⟩ : ℚ) (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3009_valid endpointValue3010_valid endpointPass3009_10
theorem atomReplay3009 : Numerics.SpanFeatureBounds (atomOwner ⟨3009,by decide⟩) (atomSpan ⟨3009,by decide⟩) (atomLeft ⟨3009,by decide⟩) (atomRight ⟨3009,by decide⟩) := by
  have hs : atomSpan ⟨3009,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3009,by decide⟩ = (⟨442401517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3009,by decide⟩ = (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3009_0_0j0
  · exact n3009_0_0j1
  · exact n3009_0_0j2
  · exact n3009_0_0j3
  · exact n3009_0_0j4
  · exact n3009_0_0j5
  · exact n3009_0_0j6
  · exact n3009_0_0j7
  · exact n3009_0_0j8
  · exact n3009_0_0j9
  · exact n3009_0_0j10
private theorem n3010_0_0j0 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t0
private theorem n3010_0_0j1 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t1
private theorem n3010_0_0j2 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t2
private theorem n3010_0_0j3 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t3
private theorem n3010_0_0j5 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t5
private theorem n3010_0_0j6 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3010_0_0v (fun _ => activeSpan125) n3010_0_0t6
private theorem n3010_0_0j7 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t7
private theorem n3010_0_0j8 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t8
private theorem n3010_0_0j9 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3010_0_0v (by simp) n3010_0_0t9
private theorem n3010_0_0j4 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3010_valid endpointValue3011_valid endpointPass3010_4
private theorem n3010_0_0j10 : SpanFeatureComponent (atomOwner ⟨3010,by decide⟩) 125 (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) (⟨256023,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3010_valid endpointValue3011_valid endpointPass3010_10
theorem atomReplay3010 : Numerics.SpanFeatureBounds (atomOwner ⟨3010,by decide⟩) (atomSpan ⟨3010,by decide⟩) (atomLeft ⟨3010,by decide⟩) (atomRight ⟨3010,by decide⟩) := by
  have hs : atomSpan ⟨3010,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3010,by decide⟩ = (⟨3539236537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3010,by decide⟩ = (⟨256023,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3010_0_0j0
  · exact n3010_0_0j1
  · exact n3010_0_0j2
  · exact n3010_0_0j3
  · exact n3010_0_0j4
  · exact n3010_0_0j5
  · exact n3010_0_0j6
  · exact n3010_0_0j7
  · exact n3010_0_0j8
  · exact n3010_0_0j9
  · exact n3010_0_0j10
private theorem n3011_0_0j0 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t0
private theorem n3011_0_0j1 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t1
private theorem n3011_0_0j2 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t2
private theorem n3011_0_0j3 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t3
private theorem n3011_0_0j5 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t5
private theorem n3011_0_0j6 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3011_0_0v (fun _ => activeSpan125) n3011_0_0t6
private theorem n3011_0_0j7 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t7
private theorem n3011_0_0j8 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t8
private theorem n3011_0_0j9 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3011_0_0v (by simp) n3011_0_0t9
private theorem n3011_0_0j4 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3011_valid endpointValue3012_valid endpointPass3011_4
private theorem n3011_0_0j10 : SpanFeatureComponent (atomOwner ⟨3011,by decide⟩) 125 (⟨256023,409600,by decide,by decide⟩ : ℚ) (⟨141571535,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3011_valid endpointValue3012_valid endpointPass3011_10
theorem atomReplay3011 : Numerics.SpanFeatureBounds (atomOwner ⟨3011,by decide⟩) (atomSpan ⟨3011,by decide⟩) (atomLeft ⟨3011,by decide⟩) (atomRight ⟨3011,by decide⟩) := by
  have hs : atomSpan ⟨3011,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3011,by decide⟩ = (⟨256023,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3011,by decide⟩ = (⟨141571535,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3011_0_0j0
  · exact n3011_0_0j1
  · exact n3011_0_0j2
  · exact n3011_0_0j3
  · exact n3011_0_0j4
  · exact n3011_0_0j5
  · exact n3011_0_0j6
  · exact n3011_0_0j7
  · exact n3011_0_0j8
  · exact n3011_0_0j9
  · exact n3011_0_0j10
private theorem n3012_0_0j0 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t0
private theorem n3012_0_0j1 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t1
private theorem n3012_0_0j2 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t2
private theorem n3012_0_0j3 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t3
private theorem n3012_0_0j5 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t5
private theorem n3012_0_0j6 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3012_0_0v (fun _ => activeSpan125) n3012_0_0t6
private theorem n3012_0_0j7 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t7
private theorem n3012_0_0j8 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t8
private theorem n3012_0_0j9 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3012_0_0v (by simp) n3012_0_0t9
private theorem n3012_0_0j4 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3012_valid endpointValue3013_valid endpointPass3012_4
private theorem n3012_0_0j10 : SpanFeatureComponent (atomOwner ⟨3012,by decide⟩) 125 (⟨141571535,226492416,by decide,by decide⟩ : ℚ) (⟨17696579,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3012_valid endpointValue3013_valid endpointPass3012_10
theorem atomReplay3012 : Numerics.SpanFeatureBounds (atomOwner ⟨3012,by decide⟩) (atomSpan ⟨3012,by decide⟩) (atomLeft ⟨3012,by decide⟩) (atomRight ⟨3012,by decide⟩) := by
  have hs : atomSpan ⟨3012,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3012,by decide⟩ = (⟨141571535,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3012,by decide⟩ = (⟨17696579,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3012_0_0j0
  · exact n3012_0_0j1
  · exact n3012_0_0j2
  · exact n3012_0_0j3
  · exact n3012_0_0j4
  · exact n3012_0_0j5
  · exact n3012_0_0j6
  · exact n3012_0_0j7
  · exact n3012_0_0j8
  · exact n3012_0_0j9
  · exact n3012_0_0j10
private theorem n3013_0_0j0 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t0
private theorem n3013_0_0j1 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t1
private theorem n3013_0_0j2 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t2
private theorem n3013_0_0j3 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t3
private theorem n3013_0_0j5 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t5
private theorem n3013_0_0j6 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3013_0_0v (fun _ => activeSpan125) n3013_0_0t6
private theorem n3013_0_0j7 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t7
private theorem n3013_0_0j8 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t8
private theorem n3013_0_0j9 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3013_0_0v (by simp) n3013_0_0t9
private theorem n3013_0_0j4 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3013_valid endpointValue3014_valid endpointPass3013_4
private theorem n3013_0_0j10 : SpanFeatureComponent (atomOwner ⟨3013,by decide⟩) 125 (⟨17696579,28311552,by decide,by decide⟩ : ℚ) (⟨131086823,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3013_valid endpointValue3014_valid endpointPass3013_10
theorem atomReplay3013 : Numerics.SpanFeatureBounds (atomOwner ⟨3013,by decide⟩) (atomSpan ⟨3013,by decide⟩) (atomLeft ⟨3013,by decide⟩) (atomRight ⟨3013,by decide⟩) := by
  have hs : atomSpan ⟨3013,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3013,by decide⟩ = (⟨17696579,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3013,by decide⟩ = (⟨131086823,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3013_0_0j0
  · exact n3013_0_0j1
  · exact n3013_0_0j2
  · exact n3013_0_0j3
  · exact n3013_0_0j4
  · exact n3013_0_0j5
  · exact n3013_0_0j6
  · exact n3013_0_0j7
  · exact n3013_0_0j8
  · exact n3013_0_0j9
  · exact n3013_0_0j10
private theorem n3014_0_0j0 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t0
private theorem n3014_0_0j1 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t1
private theorem n3014_0_0j2 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t2
private theorem n3014_0_0j3 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t3
private theorem n3014_0_0j5 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t5
private theorem n3014_0_0j6 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3014_0_0v (fun _ => activeSpan125) n3014_0_0t6
private theorem n3014_0_0j7 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t7
private theorem n3014_0_0j8 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t8
private theorem n3014_0_0j9 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3014_0_0v (by simp) n3014_0_0t9
private theorem n3014_0_0j4 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3014_valid endpointValue3015_valid endpointPass3014_4
private theorem n3014_0_0j10 : SpanFeatureComponent (atomOwner ⟨3014,by decide⟩) 125 (⟨131086823,209715200,by decide,by decide⟩ : ℚ) (⟨55302713,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3014_valid endpointValue3015_valid endpointPass3014_10
theorem atomReplay3014 : Numerics.SpanFeatureBounds (atomOwner ⟨3014,by decide⟩) (atomSpan ⟨3014,by decide⟩) (atomLeft ⟨3014,by decide⟩) (atomRight ⟨3014,by decide⟩) := by
  have hs : atomSpan ⟨3014,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3014,by decide⟩ = (⟨131086823,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3014,by decide⟩ = (⟨55302713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3014_0_0j0
  · exact n3014_0_0j1
  · exact n3014_0_0j2
  · exact n3014_0_0j3
  · exact n3014_0_0j4
  · exact n3014_0_0j5
  · exact n3014_0_0j6
  · exact n3014_0_0j7
  · exact n3014_0_0j8
  · exact n3014_0_0j9
  · exact n3014_0_0j10
private theorem n3015_0_0j0 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t0
private theorem n3015_0_0j1 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t1
private theorem n3015_0_0j2 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t2
private theorem n3015_0_0j3 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t3
private theorem n3015_0_0j5 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t5
private theorem n3015_0_0j6 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3015_0_0v (fun _ => activeSpan125) n3015_0_0t6
private theorem n3015_0_0j7 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t7
private theorem n3015_0_0j8 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t8
private theorem n3015_0_0j9 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3015_0_0v (by simp) n3015_0_0t9
private theorem n3015_0_0j4 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3015_valid endpointValue3016_valid endpointPass3015_4
private theorem n3015_0_0j10 : SpanFeatureComponent (atomOwner ⟨3015,by decide⟩) 125 (⟨55302713,88473600,by decide,by decide⟩ : ℚ) (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3015_valid endpointValue3016_valid endpointPass3015_10
theorem atomReplay3015 : Numerics.SpanFeatureBounds (atomOwner ⟨3015,by decide⟩) (atomSpan ⟨3015,by decide⟩) (atomLeft ⟨3015,by decide⟩) (atomRight ⟨3015,by decide⟩) := by
  have hs : atomSpan ⟨3015,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3015,by decide⟩ = (⟨55302713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3015,by decide⟩ = (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3015_0_0j0
  · exact n3015_0_0j1
  · exact n3015_0_0j2
  · exact n3015_0_0j3
  · exact n3015_0_0j4
  · exact n3015_0_0j5
  · exact n3015_0_0j6
  · exact n3015_0_0j7
  · exact n3015_0_0j8
  · exact n3015_0_0j9
  · exact n3015_0_0j10
private theorem n3016_0_0j0 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t0
private theorem n3016_0_0j1 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t1
private theorem n3016_0_0j2 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t2
private theorem n3016_0_0j3 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t3
private theorem n3016_0_0j5 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t5
private theorem n3016_0_0j6 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3016_0_0v (fun _ => activeSpan125) n3016_0_0t6
private theorem n3016_0_0j7 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t7
private theorem n3016_0_0j8 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t8
private theorem n3016_0_0j9 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3016_0_0v (by simp) n3016_0_0t9
private theorem n3016_0_0j4 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3016_valid endpointValue3017_valid endpointPass3016_4
private theorem n3016_0_0j10 : SpanFeatureComponent (atomOwner ⟨3016,by decide⟩) 125 (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) (⟨655451,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3016_valid endpointValue3017_valid endpointPass3016_10
theorem atomReplay3016 : Numerics.SpanFeatureBounds (atomOwner ⟨3016,by decide⟩) (atomSpan ⟨3016,by decide⟩) (atomLeft ⟨3016,by decide⟩) (atomRight ⟨3016,by decide⟩) := by
  have hs : atomSpan ⟨3016,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3016,by decide⟩ = (⟨3539404027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3016,by decide⟩ = (⟨655451,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3016_0_0j0
  · exact n3016_0_0j1
  · exact n3016_0_0j2
  · exact n3016_0_0j3
  · exact n3016_0_0j4
  · exact n3016_0_0j5
  · exact n3016_0_0j6
  · exact n3016_0_0j7
  · exact n3016_0_0j8
  · exact n3016_0_0j9
  · exact n3016_0_0j10
private theorem n3017_0_0j0 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t0
private theorem n3017_0_0j1 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t1
private theorem n3017_0_0j2 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t2
private theorem n3017_0_0j3 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t3
private theorem n3017_0_0j5 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t5
private theorem n3017_0_0j6 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3017_0_0v (fun _ => activeSpan125) n3017_0_0t6
private theorem n3017_0_0j7 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t7
private theorem n3017_0_0j8 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t8
private theorem n3017_0_0j9 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3017_0_0v (by simp) n3017_0_0t9
private theorem n3017_0_0j4 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3017_valid endpointValue3018_valid endpointPass3017_4
private theorem n3017_0_0j10 : SpanFeatureComponent (atomOwner ⟨3017,by decide⟩) 125 (⟨655451,1048576,by decide,by decide⟩ : ℚ) (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3017_valid endpointValue3018_valid endpointPass3017_10
theorem atomReplay3017 : Numerics.SpanFeatureBounds (atomOwner ⟨3017,by decide⟩) (atomSpan ⟨3017,by decide⟩) (atomLeft ⟨3017,by decide⟩) (atomRight ⟨3017,by decide⟩) := by
  have hs : atomSpan ⟨3017,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3017,by decide⟩ = (⟨655451,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3017,by decide⟩ = (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3017_0_0j0
  · exact n3017_0_0j1
  · exact n3017_0_0j2
  · exact n3017_0_0j3
  · exact n3017_0_0j4
  · exact n3017_0_0j5
  · exact n3017_0_0j6
  · exact n3017_0_0j7
  · exact n3017_0_0j8
  · exact n3017_0_0j9
  · exact n3017_0_0j10
private theorem n3018_0_0j0 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t0
private theorem n3018_0_0j1 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t1
private theorem n3018_0_0j2 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t2
private theorem n3018_0_0j3 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t3
private theorem n3018_0_0j5 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t5
private theorem n3018_0_0j6 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3018_0_0v (fun _ => activeSpan125) n3018_0_0t6
private theorem n3018_0_0j7 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t7
private theorem n3018_0_0j8 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t8
private theorem n3018_0_0j9 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3018_0_0v (by simp) n3018_0_0t9
private theorem n3018_0_0j4 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3018_valid endpointValue3019_valid endpointPass3018_4
private theorem n3018_0_0j10 : SpanFeatureComponent (atomOwner ⟨3018,by decide⟩) 125 (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) (⟨108017,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3018_valid endpointValue3019_valid endpointPass3018_10
theorem atomReplay3018 : Numerics.SpanFeatureBounds (atomOwner ⟨3018,by decide⟩) (atomSpan ⟨3018,by decide⟩) (atomLeft ⟨3018,by decide⟩) (atomRight ⟨3018,by decide⟩) := by
  have hs : atomSpan ⟨3018,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3018,by decide⟩ = (⟨707893549,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3018,by decide⟩ = (⟨108017,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3018_0_0j0
  · exact n3018_0_0j1
  · exact n3018_0_0j2
  · exact n3018_0_0j3
  · exact n3018_0_0j4
  · exact n3018_0_0j5
  · exact n3018_0_0j6
  · exact n3018_0_0j7
  · exact n3018_0_0j8
  · exact n3018_0_0j9
  · exact n3018_0_0j10
private theorem n3019_0_0j0 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t0
private theorem n3019_0_0j1 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t1
private theorem n3019_0_0j2 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t2
private theorem n3019_0_0j3 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t3
private theorem n3019_0_0j5 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t5
private theorem n3019_0_0j6 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3019_0_0v (fun _ => activeSpan125) n3019_0_0t6
private theorem n3019_0_0j7 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t7
private theorem n3019_0_0j8 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t8
private theorem n3019_0_0j9 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3019_0_0v (by simp) n3019_0_0t9
private theorem n3019_0_0j4 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3019_valid endpointValue3020_valid endpointPass3019_4
private theorem n3019_0_0j10 : SpanFeatureComponent (atomOwner ⟨3019,by decide⟩) 125 (⟨108017,172800,by decide,by decide⟩ : ℚ) (⟨131093901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3019_valid endpointValue3020_valid endpointPass3019_10
theorem atomReplay3019 : Numerics.SpanFeatureBounds (atomOwner ⟨3019,by decide⟩) (atomSpan ⟨3019,by decide⟩) (atomLeft ⟨3019,by decide⟩) (atomRight ⟨3019,by decide⟩) := by
  have hs : atomSpan ⟨3019,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3019,by decide⟩ = (⟨108017,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3019,by decide⟩ = (⟨131093901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3019_0_0j0
  · exact n3019_0_0j1
  · exact n3019_0_0j2
  · exact n3019_0_0j3
  · exact n3019_0_0j4
  · exact n3019_0_0j5
  · exact n3019_0_0j6
  · exact n3019_0_0j7
  · exact n3019_0_0j8
  · exact n3019_0_0j9
  · exact n3019_0_0j10
private theorem n3020_0_0j0 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t0
private theorem n3020_0_0j1 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t1
private theorem n3020_0_0j2 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t2
private theorem n3020_0_0j3 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t3
private theorem n3020_0_0j5 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t5
private theorem n3020_0_0j6 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3020_0_0v (fun _ => activeSpan125) n3020_0_0t6
private theorem n3020_0_0j7 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t7
private theorem n3020_0_0j8 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t8
private theorem n3020_0_0j9 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3020_0_0v (by simp) n3020_0_0t9
private theorem n3020_0_0j4 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3020_valid endpointValue3021_valid endpointPass3020_4
private theorem n3020_0_0j10 : SpanFeatureComponent (atomOwner ⟨3020,by decide⟩) 125 (⟨131093901,209715200,by decide,by decide⟩ : ℚ) (⟨442446319,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3020_valid endpointValue3021_valid endpointPass3020_10
theorem atomReplay3020 : Numerics.SpanFeatureBounds (atomOwner ⟨3020,by decide⟩) (atomSpan ⟨3020,by decide⟩) (atomLeft ⟨3020,by decide⟩) (atomRight ⟨3020,by decide⟩) := by
  have hs : atomSpan ⟨3020,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3020,by decide⟩ = (⟨131093901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3020,by decide⟩ = (⟨442446319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3020_0_0j0
  · exact n3020_0_0j1
  · exact n3020_0_0j2
  · exact n3020_0_0j3
  · exact n3020_0_0j4
  · exact n3020_0_0j5
  · exact n3020_0_0j6
  · exact n3020_0_0j7
  · exact n3020_0_0j8
  · exact n3020_0_0j9
  · exact n3020_0_0j10
private theorem n3021_0_0j0 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t0
private theorem n3021_0_0j1 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t1
private theorem n3021_0_0j2 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t2
private theorem n3021_0_0j3 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t3
private theorem n3021_0_0j5 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t5
private theorem n3021_0_0j6 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3021_0_0v (fun _ => activeSpan125) n3021_0_0t6
private theorem n3021_0_0j7 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t7
private theorem n3021_0_0j8 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t8
private theorem n3021_0_0j9 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3021_0_0v (by simp) n3021_0_0t9
private theorem n3021_0_0j4 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3021_valid endpointValue3022_valid endpointPass3021_4
private theorem n3021_0_0j10 : SpanFeatureComponent (atomOwner ⟨3021,by decide⟩) 125 (⟨442446319,707788800,by decide,by decide⟩ : ℚ) (⟨141584269,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3021_valid endpointValue3022_valid endpointPass3021_10
theorem atomReplay3021 : Numerics.SpanFeatureBounds (atomOwner ⟨3021,by decide⟩) (atomSpan ⟨3021,by decide⟩) (atomLeft ⟨3021,by decide⟩) (atomRight ⟨3021,by decide⟩) := by
  have hs : atomSpan ⟨3021,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3021,by decide⟩ = (⟨442446319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3021,by decide⟩ = (⟨141584269,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3021_0_0j0
  · exact n3021_0_0j1
  · exact n3021_0_0j2
  · exact n3021_0_0j3
  · exact n3021_0_0j4
  · exact n3021_0_0j5
  · exact n3021_0_0j6
  · exact n3021_0_0j7
  · exact n3021_0_0j8
  · exact n3021_0_0j9
  · exact n3021_0_0j10
private theorem n3022_0_0j0 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t0
private theorem n3022_0_0j1 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t1
private theorem n3022_0_0j2 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t2
private theorem n3022_0_0j3 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t3
private theorem n3022_0_0j5 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t5
private theorem n3022_0_0j6 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3022_0_0v (fun _ => activeSpan125) n3022_0_0t6
private theorem n3022_0_0j7 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t7
private theorem n3022_0_0j8 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t8
private theorem n3022_0_0j9 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3022_0_0v (by simp) n3022_0_0t9
private theorem n3022_0_0j4 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3022_valid endpointValue3023_valid endpointPass3022_4
private theorem n3022_0_0j10 : SpanFeatureComponent (atomOwner ⟨3022,by decide⟩) 125 (⟨141584269,226492416,by decide,by decide⟩ : ℚ) (⟨409681,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3022_valid endpointValue3023_valid endpointPass3022_10
theorem atomReplay3022 : Numerics.SpanFeatureBounds (atomOwner ⟨3022,by decide⟩) (atomSpan ⟨3022,by decide⟩) (atomLeft ⟨3022,by decide⟩) (atomRight ⟨3022,by decide⟩) := by
  have hs : atomSpan ⟨3022,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3022,by decide⟩ = (⟨141584269,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3022,by decide⟩ = (⟨409681,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3022_0_0j0
  · exact n3022_0_0j1
  · exact n3022_0_0j2
  · exact n3022_0_0j3
  · exact n3022_0_0j4
  · exact n3022_0_0j5
  · exact n3022_0_0j6
  · exact n3022_0_0j7
  · exact n3022_0_0j8
  · exact n3022_0_0j9
  · exact n3022_0_0j10
private theorem n3023_0_0j0 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t0
private theorem n3023_0_0j1 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t1
private theorem n3023_0_0j2 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t2
private theorem n3023_0_0j3 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t3
private theorem n3023_0_0j5 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t5
private theorem n3023_0_0j6 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3023_0_0v (fun _ => activeSpan125) n3023_0_0t6
private theorem n3023_0_0j7 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t7
private theorem n3023_0_0j8 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t8
private theorem n3023_0_0j9 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3023_0_0v (by simp) n3023_0_0t9
private theorem n3023_0_0j4 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3023_valid endpointValue3024_valid endpointPass3023_4
private theorem n3023_0_0j10 : SpanFeatureComponent (atomOwner ⟨3023,by decide⟩) 125 (⟨409681,655360,by decide,by decide⟩ : ℚ) (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3023_valid endpointValue3024_valid endpointPass3023_10
theorem atomReplay3023 : Numerics.SpanFeatureBounds (atomOwner ⟨3023,by decide⟩) (atomSpan ⟨3023,by decide⟩) (atomLeft ⟨3023,by decide⟩) (atomRight ⟨3023,by decide⟩) := by
  have hs : atomSpan ⟨3023,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3023,by decide⟩ = (⟨409681,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3023,by decide⟩ = (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3023_0_0j0
  · exact n3023_0_0j1
  · exact n3023_0_0j2
  · exact n3023_0_0j3
  · exact n3023_0_0j4
  · exact n3023_0_0j5
  · exact n3023_0_0j6
  · exact n3023_0_0j7
  · exact n3023_0_0j8
  · exact n3023_0_0j9
  · exact n3023_0_0j10
private theorem n3024_0_0j0 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t0
private theorem n3024_0_0j1 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t1
private theorem n3024_0_0j2 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t2
private theorem n3024_0_0j3 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t3
private theorem n3024_0_0j5 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t5
private theorem n3024_0_0j6 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3024_0_0v (fun _ => activeSpan125) n3024_0_0t6
private theorem n3024_0_0j7 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t7
private theorem n3024_0_0j8 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t8
private theorem n3024_0_0j9 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3024_0_0v (by simp) n3024_0_0t9
private theorem n3024_0_0j4 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3024_valid endpointValue3025_valid endpointPass3024_4
private theorem n3024_0_0j10 : SpanFeatureComponent (atomOwner ⟨3024,by decide⟩) 125 (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) (⟨442465109,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3024_valid endpointValue3025_valid endpointPass3024_10
theorem atomReplay3024 : Numerics.SpanFeatureBounds (atomOwner ⟨3024,by decide⟩) (atomSpan ⟨3024,by decide⟩) (atomLeft ⟨3024,by decide⟩) (atomRight ⟨3024,by decide⟩) := by
  have hs : atomSpan ⟨3024,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3024,by decide⟩ = (⟨3539681891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3024,by decide⟩ = (⟨442465109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3024_0_0j0
  · exact n3024_0_0j1
  · exact n3024_0_0j2
  · exact n3024_0_0j3
  · exact n3024_0_0j4
  · exact n3024_0_0j5
  · exact n3024_0_0j6
  · exact n3024_0_0j7
  · exact n3024_0_0j8
  · exact n3024_0_0j9
  · exact n3024_0_0j10
private theorem n3025_0_0j0 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t0
private theorem n3025_0_0j1 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t1
private theorem n3025_0_0j2 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t2
private theorem n3025_0_0j3 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t3
private theorem n3025_0_0j5 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t5
private theorem n3025_0_0j6 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3025_0_0v (fun _ => activeSpan125) n3025_0_0t6
private theorem n3025_0_0j7 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t7
private theorem n3025_0_0j8 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t8
private theorem n3025_0_0j9 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3025_0_0v (by simp) n3025_0_0t9
private theorem n3025_0_0j4 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3025_valid endpointValue3026_valid endpointPass3025_4
private theorem n3025_0_0j10 : SpanFeatureComponent (atomOwner ⟨3025,by decide⟩) 125 (⟨442465109,707788800,by decide,by decide⟩ : ℚ) (⟨131102251,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3025_valid endpointValue3026_valid endpointPass3025_10
theorem atomReplay3025 : Numerics.SpanFeatureBounds (atomOwner ⟨3025,by decide⟩) (atomSpan ⟨3025,by decide⟩) (atomLeft ⟨3025,by decide⟩) (atomRight ⟨3025,by decide⟩) := by
  have hs : atomSpan ⟨3025,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3025,by decide⟩ = (⟨442465109,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3025,by decide⟩ = (⟨131102251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3025_0_0j0
  · exact n3025_0_0j1
  · exact n3025_0_0j2
  · exact n3025_0_0j3
  · exact n3025_0_0j4
  · exact n3025_0_0j5
  · exact n3025_0_0j6
  · exact n3025_0_0j7
  · exact n3025_0_0j8
  · exact n3025_0_0j9
  · exact n3025_0_0j10
private theorem n3026_0_0j0 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t0
private theorem n3026_0_0j1 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t1
private theorem n3026_0_0j2 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t2
private theorem n3026_0_0j3 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t3
private theorem n3026_0_0j5 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t5
private theorem n3026_0_0j6 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3026_0_0v (fun _ => activeSpan125) n3026_0_0t6
private theorem n3026_0_0j7 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t7
private theorem n3026_0_0j8 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t8
private theorem n3026_0_0j9 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3026_0_0v (by simp) n3026_0_0t9
private theorem n3026_0_0j4 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3026_valid endpointValue3027_valid endpointPass3026_4
private theorem n3026_0_0j10 : SpanFeatureComponent (atomOwner ⟨3026,by decide⟩) 125 (⟨131102251,209715200,by decide,by decide⟩ : ℚ) (⟨276547,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3026_valid endpointValue3027_valid endpointPass3026_10
theorem atomReplay3026 : Numerics.SpanFeatureBounds (atomOwner ⟨3026,by decide⟩) (atomSpan ⟨3026,by decide⟩) (atomLeft ⟨3026,by decide⟩) (atomRight ⟨3026,by decide⟩) := by
  have hs : atomSpan ⟨3026,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3026,by decide⟩ = (⟨131102251,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3026,by decide⟩ = (⟨276547,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3026_0_0j0
  · exact n3026_0_0j1
  · exact n3026_0_0j2
  · exact n3026_0_0j3
  · exact n3026_0_0j4
  · exact n3026_0_0j5
  · exact n3026_0_0j6
  · exact n3026_0_0j7
  · exact n3026_0_0j8
  · exact n3026_0_0j9
  · exact n3026_0_0j10
private theorem n3027_0_0j0 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t0
private theorem n3027_0_0j1 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t1
private theorem n3027_0_0j2 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t2
private theorem n3027_0_0j3 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t3
private theorem n3027_0_0j5 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t5
private theorem n3027_0_0j6 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3027_0_0v (fun _ => activeSpan125) n3027_0_0t6
private theorem n3027_0_0j7 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t7
private theorem n3027_0_0j8 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t8
private theorem n3027_0_0j9 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3027_0_0v (by simp) n3027_0_0t9
private theorem n3027_0_0j4 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3027_valid endpointValue3028_valid endpointPass3027_4
private theorem n3027_0_0j10 : SpanFeatureComponent (atomOwner ⟨3027,by decide⟩) 125 (⟨276547,442368,by decide,by decide⟩ : ℚ) (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3027_valid endpointValue3028_valid endpointPass3027_10
theorem atomReplay3027 : Numerics.SpanFeatureBounds (atomOwner ⟨3027,by decide⟩) (atomSpan ⟨3027,by decide⟩) (atomLeft ⟨3027,by decide⟩) (atomRight ⟨3027,by decide⟩) := by
  have hs : atomSpan ⟨3027,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3027,by decide⟩ = (⟨276547,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3027,by decide⟩ = (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3027_0_0j0
  · exact n3027_0_0j1
  · exact n3027_0_0j2
  · exact n3027_0_0j3
  · exact n3027_0_0j4
  · exact n3027_0_0j5
  · exact n3027_0_0j6
  · exact n3027_0_0j7
  · exact n3027_0_0j8
  · exact n3027_0_0j9
  · exact n3027_0_0j10
private theorem n3028_0_0j0 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t0
private theorem n3028_0_0j1 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t1
private theorem n3028_0_0j2 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t2
private theorem n3028_0_0j3 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t3
private theorem n3028_0_0j5 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t5
private theorem n3028_0_0j6 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3028_0_0v (fun _ => activeSpan125) n3028_0_0t6
private theorem n3028_0_0j7 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t7
private theorem n3028_0_0j8 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t8
private theorem n3028_0_0j9 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3028_0_0v (by simp) n3028_0_0t9
private theorem n3028_0_0j4 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3028_valid endpointValue3029_valid endpointPass3028_4
private theorem n3028_0_0j10 : SpanFeatureComponent (atomOwner ⟨3028,by decide⟩) 125 (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3028_valid endpointValue3029_valid endpointPass3028_10
theorem atomReplay3028 : Numerics.SpanFeatureBounds (atomOwner ⟨3028,by decide⟩) (atomSpan ⟨3028,by decide⟩) (atomLeft ⟨3028,by decide⟩) (atomRight ⟨3028,by decide⟩) := by
  have hs : atomSpan ⟨3028,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3028,by decide⟩ = (⟨1048836253,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3028,by decide⟩ = (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3028_0_0j0
  · exact n3028_0_0j1
  · exact n3028_0_0j2
  · exact n3028_0_0j3
  · exact n3028_0_0j4
  · exact n3028_0_0j5
  · exact n3028_0_0j6
  · exact n3028_0_0j7
  · exact n3028_0_0j8
  · exact n3028_0_0j9
  · exact n3028_0_0j10
private theorem n3029_0_0j0 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t0
private theorem n3029_0_0j1 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t1
private theorem n3029_0_0j2 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t2
private theorem n3029_0_0j3 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t3
private theorem n3029_0_0j5 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t5
private theorem n3029_0_0j6 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3029_0_0v (fun _ => activeSpan125) n3029_0_0t6
private theorem n3029_0_0j7 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t7
private theorem n3029_0_0j8 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t8
private theorem n3029_0_0j9 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3029_0_0v (by simp) n3029_0_0t9
private theorem n3029_0_0j4 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3029_valid endpointValue3030_valid endpointPass3029_4
private theorem n3029_0_0j10 : SpanFeatureComponent (atomOwner ⟨3029,by decide⟩) 125 (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3029_valid endpointValue3030_valid endpointPass3029_10
theorem atomReplay3029 : Numerics.SpanFeatureBounds (atomOwner ⟨3029,by decide⟩) (atomSpan ⟨3029,by decide⟩) (atomLeft ⟨3029,by decide⟩) (atomRight ⟨3029,by decide⟩) := by
  have hs : atomSpan ⟨3029,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3029,by decide⟩ = (⟨707968667,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3029,by decide⟩ = (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3029_0_0j0
  · exact n3029_0_0j1
  · exact n3029_0_0j2
  · exact n3029_0_0j3
  · exact n3029_0_0j4
  · exact n3029_0_0j5
  · exact n3029_0_0j6
  · exact n3029_0_0j7
  · exact n3029_0_0j8
  · exact n3029_0_0j9
  · exact n3029_0_0j10
private theorem n3030_0_0j0 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t0
private theorem n3030_0_0j1 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t1
private theorem n3030_0_0j2 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t2
private theorem n3030_0_0j3 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t3
private theorem n3030_0_0j5 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t5
private theorem n3030_0_0j6 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3030_0_0v (fun _ => activeSpan125) n3030_0_0t6
private theorem n3030_0_0j7 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t7
private theorem n3030_0_0j8 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t8
private theorem n3030_0_0j9 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3030_0_0v (by simp) n3030_0_0t9
private theorem n3030_0_0j4 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3030_valid endpointValue3031_valid endpointPass3030_4
private theorem n3030_0_0j10 : SpanFeatureComponent (atomOwner ⟨3030,by decide⟩) 125 (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) (⟨16388361,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3030_valid endpointValue3031_valid endpointPass3030_10
theorem atomReplay3030 : Numerics.SpanFeatureBounds (atomOwner ⟨3030,by decide⟩) (atomSpan ⟨3030,by decide⟩) (atomLeft ⟨3030,by decide⟩) (atomRight ⟨3030,by decide⟩) := by
  have hs : atomSpan ⟨3030,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3030,by decide⟩ = (⟨28318916341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3030,by decide⟩ = (⟨16388361,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3030_0_0j0
  · exact n3030_0_0j1
  · exact n3030_0_0j2
  · exact n3030_0_0j3
  · exact n3030_0_0j4
  · exact n3030_0_0j5
  · exact n3030_0_0j6
  · exact n3030_0_0j7
  · exact n3030_0_0j8
  · exact n3030_0_0j9
  · exact n3030_0_0j10
private theorem n3031_0_0j0 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t0
private theorem n3031_0_0j1 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t1
private theorem n3031_0_0j2 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t2
private theorem n3031_0_0j3 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t3
private theorem n3031_0_0j5 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t5
private theorem n3031_0_0j6 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3031_0_0v (fun _ => activeSpan125) n3031_0_0t6
private theorem n3031_0_0j7 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t7
private theorem n3031_0_0j8 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t8
private theorem n3031_0_0j9 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3031_0_0v (by simp) n3031_0_0t9
private theorem n3031_0_0j4 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3031_valid endpointValue3032_valid endpointPass3031_4
private theorem n3031_0_0j10 : SpanFeatureComponent (atomOwner ⟨3031,by decide⟩) 125 (⟨16388361,26214400,by decide,by decide⟩ : ℚ) (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3031_valid endpointValue3032_valid endpointPass3031_10
theorem atomReplay3031 : Numerics.SpanFeatureBounds (atomOwner ⟨3031,by decide⟩) (atomSpan ⟨3031,by decide⟩) (atomLeft ⟨3031,by decide⟩) (atomRight ⟨3031,by decide⟩) := by
  have hs : atomSpan ⟨3031,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3031,by decide⟩ = (⟨16388361,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3031,by decide⟩ = (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3031_0_0j0
  · exact n3031_0_0j1
  · exact n3031_0_0j2
  · exact n3031_0_0j3
  · exact n3031_0_0j4
  · exact n3031_0_0j5
  · exact n3031_0_0j6
  · exact n3031_0_0j7
  · exact n3031_0_0j8
  · exact n3031_0_0j9
  · exact n3031_0_0j10
private theorem n3032_0_0j0 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t0
private theorem n3032_0_0j1 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t1
private theorem n3032_0_0j2 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t2
private theorem n3032_0_0j3 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t3
private theorem n3032_0_0j5 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t5
private theorem n3032_0_0j6 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3032_0_0v (fun _ => activeSpan125) n3032_0_0t6
private theorem n3032_0_0j7 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t7
private theorem n3032_0_0j8 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t8
private theorem n3032_0_0j9 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3032_0_0v (by simp) n3032_0_0t9
private theorem n3032_0_0j4 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3032_valid endpointValue3033_valid endpointPass3032_4
private theorem n3032_0_0j10 : SpanFeatureComponent (atomOwner ⟨3032,by decide⟩) 125 (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3032_valid endpointValue3033_valid endpointPass3032_10
theorem atomReplay3032 : Numerics.SpanFeatureBounds (atomOwner ⟨3032,by decide⟩) (atomSpan ⟨3032,by decide⟩) (atomLeft ⟨3032,by decide⟩) (atomRight ⟨3032,by decide⟩) := by
  have hs : atomSpan ⟨3032,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3032,by decide⟩ = (⟨1132770443,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3032,by decide⟩ = (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3032_0_0j0
  · exact n3032_0_0j1
  · exact n3032_0_0j2
  · exact n3032_0_0j3
  · exact n3032_0_0j4
  · exact n3032_0_0j5
  · exact n3032_0_0j6
  · exact n3032_0_0j7
  · exact n3032_0_0j8
  · exact n3032_0_0j9
  · exact n3032_0_0j10
private theorem n3033_0_0j0 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t0
private theorem n3033_0_0j1 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t1
private theorem n3033_0_0j2 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t2
private theorem n3033_0_0j3 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t3
private theorem n3033_0_0j5 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t5
private theorem n3033_0_0j6 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3033_0_0v (fun _ => activeSpan125) n3033_0_0t6
private theorem n3033_0_0j7 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t7
private theorem n3033_0_0j8 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t8
private theorem n3033_0_0j9 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3033_0_0v (by simp) n3033_0_0t9
private theorem n3033_0_0j4 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3033_valid endpointValue3034_valid endpointPass3033_4
private theorem n3033_0_0j10 : SpanFeatureComponent (atomOwner ⟨3033,by decide⟩) 125 (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) (⟨209774911,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3033_valid endpointValue3034_valid endpointPass3033_10
theorem atomReplay3033 : Numerics.SpanFeatureBounds (atomOwner ⟨3033,by decide⟩) (atomSpan ⟨3033,by decide⟩) (atomLeft ⟨3033,by decide⟩) (atomRight ⟨3033,by decide⟩) := by
  have hs : atomSpan ⟨3033,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3033,by decide⟩ = (⟨3539929517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3033,by decide⟩ = (⟨209774911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3033_0_0j0
  · exact n3033_0_0j1
  · exact n3033_0_0j2
  · exact n3033_0_0j3
  · exact n3033_0_0j4
  · exact n3033_0_0j5
  · exact n3033_0_0j6
  · exact n3033_0_0j7
  · exact n3033_0_0j8
  · exact n3033_0_0j9
  · exact n3033_0_0j10
private theorem n3034_0_0j0 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t0
private theorem n3034_0_0j1 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t1
private theorem n3034_0_0j2 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t2
private theorem n3034_0_0j3 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t3
private theorem n3034_0_0j5 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t5
private theorem n3034_0_0j6 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3034_0_0v (fun _ => activeSpan125) n3034_0_0t6
private theorem n3034_0_0j7 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t7
private theorem n3034_0_0j8 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t8
private theorem n3034_0_0j9 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3034_0_0v (by simp) n3034_0_0t9
private theorem n3034_0_0j4 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3034_valid endpointValue3035_valid endpointPass3034_4
private theorem n3034_0_0j10 : SpanFeatureComponent (atomOwner ⟨3034,by decide⟩) 125 (⟨209774911,335544320,by decide,by decide⟩ : ℚ) (⟨55312093,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3034_valid endpointValue3035_valid endpointPass3034_10
theorem atomReplay3034 : Numerics.SpanFeatureBounds (atomOwner ⟨3034,by decide⟩) (atomSpan ⟨3034,by decide⟩) (atomLeft ⟨3034,by decide⟩) (atomRight ⟨3034,by decide⟩) := by
  have hs : atomSpan ⟨3034,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3034,by decide⟩ = (⟨209774911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3034,by decide⟩ = (⟨55312093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3034_0_0j0
  · exact n3034_0_0j1
  · exact n3034_0_0j2
  · exact n3034_0_0j3
  · exact n3034_0_0j4
  · exact n3034_0_0j5
  · exact n3034_0_0j6
  · exact n3034_0_0j7
  · exact n3034_0_0j8
  · exact n3034_0_0j9
  · exact n3034_0_0j10
private theorem n3035_0_0j0 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t0
private theorem n3035_0_0j1 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t1
private theorem n3035_0_0j2 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t2
private theorem n3035_0_0j3 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t3
private theorem n3035_0_0j5 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t5
private theorem n3035_0_0j6 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3035_0_0v (fun _ => activeSpan125) n3035_0_0t6
private theorem n3035_0_0j7 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t7
private theorem n3035_0_0j8 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t8
private theorem n3035_0_0j9 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3035_0_0v (by simp) n3035_0_0t9
private theorem n3035_0_0j4 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3035_valid endpointValue3036_valid endpointPass3035_4
private theorem n3035_0_0j10 : SpanFeatureComponent (atomOwner ⟨3035,by decide⟩) 125 (⟨55312093,88473600,by decide,by decide⟩ : ℚ) (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3035_valid endpointValue3036_valid endpointPass3035_10
theorem atomReplay3035 : Numerics.SpanFeatureBounds (atomOwner ⟨3035,by decide⟩) (atomSpan ⟨3035,by decide⟩) (atomLeft ⟨3035,by decide⟩) (atomRight ⟨3035,by decide⟩) := by
  have hs : atomSpan ⟨3035,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3035,by decide⟩ = (⟨55312093,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3035,by decide⟩ = (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3035_0_0j0
  · exact n3035_0_0j1
  · exact n3035_0_0j2
  · exact n3035_0_0j3
  · exact n3035_0_0j4
  · exact n3035_0_0j5
  · exact n3035_0_0j6
  · exact n3035_0_0j7
  · exact n3035_0_0j8
  · exact n3035_0_0j9
  · exact n3035_0_0j10
private theorem n3036_0_0j0 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t0
private theorem n3036_0_0j1 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t1
private theorem n3036_0_0j2 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t2
private theorem n3036_0_0j3 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t3
private theorem n3036_0_0j5 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t5
private theorem n3036_0_0j6 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3036_0_0v (fun _ => activeSpan125) n3036_0_0t6
private theorem n3036_0_0j7 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t7
private theorem n3036_0_0j8 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t8
private theorem n3036_0_0j9 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3036_0_0v (by simp) n3036_0_0t9
private theorem n3036_0_0j4 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3036_valid endpointValue3037_valid endpointPass3036_4
private theorem n3036_0_0j10 : SpanFeatureComponent (atomOwner ⟨3036,by decide⟩) 125 (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) (⟨5244473,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3036_valid endpointValue3037_valid endpointPass3036_10
theorem atomReplay3036 : Numerics.SpanFeatureBounds (atomOwner ⟨3036,by decide⟩) (atomSpan ⟨3036,by decide⟩) (atomLeft ⟨3036,by decide⟩) (atomRight ⟨3036,by decide⟩) := by
  have hs : atomSpan ⟨3036,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3036,by decide⟩ = (⟨28319972023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3036,by decide⟩ = (⟨5244473,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3036_0_0j0
  · exact n3036_0_0j1
  · exact n3036_0_0j2
  · exact n3036_0_0j3
  · exact n3036_0_0j4
  · exact n3036_0_0j5
  · exact n3036_0_0j6
  · exact n3036_0_0j7
  · exact n3036_0_0j8
  · exact n3036_0_0j9
  · exact n3036_0_0j10
private theorem n3037_0_0j0 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t0
private theorem n3037_0_0j1 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t1
private theorem n3037_0_0j2 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t2
private theorem n3037_0_0j3 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t3
private theorem n3037_0_0j5 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t5
private theorem n3037_0_0j6 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3037_0_0v (fun _ => activeSpan125) n3037_0_0t6
private theorem n3037_0_0j7 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t7
private theorem n3037_0_0j8 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t8
private theorem n3037_0_0j9 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3037_0_0v (by simp) n3037_0_0t9
private theorem n3037_0_0j4 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3037_valid endpointValue3038_valid endpointPass3037_4
private theorem n3037_0_0j10 : SpanFeatureComponent (atomOwner ⟨3037,by decide⟩) 125 (⟨5244473,8388608,by decide,by decide⟩ : ℚ) (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3037_valid endpointValue3038_valid endpointPass3037_10
theorem atomReplay3037 : Numerics.SpanFeatureBounds (atomOwner ⟨3037,by decide⟩) (atomSpan ⟨3037,by decide⟩) (atomLeft ⟨3037,by decide⟩) (atomRight ⟨3037,by decide⟩) := by
  have hs : atomSpan ⟨3037,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3037,by decide⟩ = (⟨5244473,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3037,by decide⟩ = (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3037_0_0j0
  · exact n3037_0_0j1
  · exact n3037_0_0j2
  · exact n3037_0_0j3
  · exact n3037_0_0j4
  · exact n3037_0_0j5
  · exact n3037_0_0j6
  · exact n3037_0_0j7
  · exact n3037_0_0j8
  · exact n3037_0_0j9
  · exact n3037_0_0j10
private theorem n3038_0_0j0 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t0
private theorem n3038_0_0j1 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t1
private theorem n3038_0_0j2 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t2
private theorem n3038_0_0j3 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t3
private theorem n3038_0_0j5 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t5
private theorem n3038_0_0j6 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3038_0_0v (fun _ => activeSpan125) n3038_0_0t6
private theorem n3038_0_0j7 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t7
private theorem n3038_0_0j8 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t8
private theorem n3038_0_0j9 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3038_0_0v (by simp) n3038_0_0t9
private theorem n3038_0_0j4 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3038_valid endpointValue3039_valid endpointPass3038_4
private theorem n3038_0_0j10 : SpanFeatureComponent (atomOwner ⟨3038,by decide⟩) 125 (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) (⟨88501637,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3038_valid endpointValue3039_valid endpointPass3038_10
theorem atomReplay3038 : Numerics.SpanFeatureBounds (atomOwner ⟨3038,by decide⟩) (atomSpan ⟨3038,by decide⟩) (atomLeft ⟨3038,by decide⟩) (atomRight ⟨3038,by decide⟩) := by
  have hs : atomSpan ⟨3038,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3038,by decide⟩ = (⟨28320338141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3038,by decide⟩ = (⟨88501637,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3038_0_0j0
  · exact n3038_0_0j1
  · exact n3038_0_0j2
  · exact n3038_0_0j3
  · exact n3038_0_0j4
  · exact n3038_0_0j5
  · exact n3038_0_0j6
  · exact n3038_0_0j7
  · exact n3038_0_0j8
  · exact n3038_0_0j9
  · exact n3038_0_0j10
private theorem n3039_0_0j0 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t0
private theorem n3039_0_0j1 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t1
private theorem n3039_0_0j2 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t2
private theorem n3039_0_0j3 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t3
private theorem n3039_0_0j5 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t5
private theorem n3039_0_0j6 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3039_0_0v (fun _ => activeSpan125) n3039_0_0t6
private theorem n3039_0_0j7 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t7
private theorem n3039_0_0j8 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t8
private theorem n3039_0_0j9 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3039_0_0v (by simp) n3039_0_0t9
private theorem n3039_0_0j4 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3039_valid endpointValue3040_valid endpointPass3039_4
private theorem n3039_0_0j10 : SpanFeatureComponent (atomOwner ⟨3039,by decide⟩) 125 (⟨88501637,141557760,by decide,by decide⟩ : ℚ) (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3039_valid endpointValue3040_valid endpointPass3039_10
theorem atomReplay3039 : Numerics.SpanFeatureBounds (atomOwner ⟨3039,by decide⟩) (atomSpan ⟨3039,by decide⟩) (atomLeft ⟨3039,by decide⟩) (atomRight ⟨3039,by decide⟩) := by
  have hs : atomSpan ⟨3039,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3039,by decide⟩ = (⟨88501637,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3039,by decide⟩ = (⟨1048915233,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3039_0_0j0
  · exact n3039_0_0j1
  · exact n3039_0_0j2
  · exact n3039_0_0j3
  · exact n3039_0_0j4
  · exact n3039_0_0j5
  · exact n3039_0_0j6
  · exact n3039_0_0j7
  · exact n3039_0_0j8
  · exact n3039_0_0j9
  · exact n3039_0_0j10

theorem replayPart94 : CoversIndices AtomReplayed 3008 3040 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3008 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3008
  · intro h
    exact atomReplay3009
  · intro h
    exact atomReplay3010
  · intro h
    exact atomReplay3011
  · intro h
    exact atomReplay3012
  · intro h
    exact atomReplay3013
  · intro h
    exact atomReplay3014
  · intro h
    exact atomReplay3015
  · intro h
    exact atomReplay3016
  · intro h
    exact atomReplay3017
  · intro h
    exact atomReplay3018
  · intro h
    exact atomReplay3019
  · intro h
    exact atomReplay3020
  · intro h
    exact atomReplay3021
  · intro h
    exact atomReplay3022
  · intro h
    exact atomReplay3023
  · intro h
    exact atomReplay3024
  · intro h
    exact atomReplay3025
  · intro h
    exact atomReplay3026
  · intro h
    exact atomReplay3027
  · intro h
    exact atomReplay3028
  · intro h
    exact atomReplay3029
  · intro h
    exact atomReplay3030
  · intro h
    exact atomReplay3031
  · intro h
    exact atomReplay3032
  · intro h
    exact atomReplay3033
  · intro h
    exact atomReplay3034
  · intro h
    exact atomReplay3035
  · intro h
    exact atomReplay3036
  · intro h
    exact atomReplay3037
  · intro h
    exact atomReplay3038
  · intro h
    exact atomReplay3039
end Frankl.CertificateFeature
