import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part219
import Frankl.CertificateFeatureReplay.Part217
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7008_0_0j0 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t0
private theorem n7008_0_0j1 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t1
private theorem n7008_0_0j2 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t2
private theorem n7008_0_0j3 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t3
private theorem n7008_0_0j5 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t5
private theorem n7008_0_0j6 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7008_0_0v (fun _ => activeSpan131) n7008_0_0t6
private theorem n7008_0_0j7 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t7
private theorem n7008_0_0j8 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t8
private theorem n7008_0_0j9 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7008_0_0v (by simp) n7008_0_0t9
private theorem n7008_0_0j4 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7008_valid endpointValue7009_valid endpointPass7008_4
private theorem n7008_0_0j10 : SpanFeatureComponent (atomOwner ⟨7008,by decide⟩) 131 (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7008_valid endpointValue7009_valid endpointPass7008_10
theorem atomReplay7008 : Numerics.SpanFeatureBounds (atomOwner ⟨7008,by decide⟩) (atomSpan ⟨7008,by decide⟩) (atomLeft ⟨7008,by decide⟩) (atomRight ⟨7008,by decide⟩) := by
  have hs : atomSpan ⟨7008,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7008,by decide⟩ = (⟨1101888777,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7008,by decide⟩ = (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7008_0_0j0
  · exact n7008_0_0j1
  · exact n7008_0_0j2
  · exact n7008_0_0j3
  · exact n7008_0_0j4
  · exact n7008_0_0j5
  · exact n7008_0_0j6
  · exact n7008_0_0j7
  · exact n7008_0_0j8
  · exact n7008_0_0j9
  · exact n7008_0_0j10
private theorem n7009_0_0j0 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t0
private theorem n7009_0_0j1 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t1
private theorem n7009_0_0j2 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t2
private theorem n7009_0_0j3 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t3
private theorem n7009_0_0j5 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t5
private theorem n7009_0_0j6 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7009_0_0v (fun _ => activeSpan131) n7009_0_0t6
private theorem n7009_0_0j7 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t7
private theorem n7009_0_0j8 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t8
private theorem n7009_0_0j9 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7009_0_0v (by simp) n7009_0_0t9
private theorem n7009_0_0j4 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7009_valid endpointValue7010_valid endpointPass7009_4
private theorem n7009_0_0j10 : SpanFeatureComponent (atomOwner ⟨7009,by decide⟩) 131 (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7009_valid endpointValue7010_valid endpointPass7009_10
theorem atomReplay7009 : Numerics.SpanFeatureBounds (atomOwner ⟨7009,by decide⟩) (atomSpan ⟨7009,by decide⟩) (atomLeft ⟨7009,by decide⟩) (atomRight ⟨7009,by decide⟩) := by
  have hs : atomSpan ⟨7009,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7009,by decide⟩ = (⟨3718927837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7009,by decide⟩ = (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7009_0_0j0
  · exact n7009_0_0j1
  · exact n7009_0_0j2
  · exact n7009_0_0j3
  · exact n7009_0_0j4
  · exact n7009_0_0j5
  · exact n7009_0_0j6
  · exact n7009_0_0j7
  · exact n7009_0_0j8
  · exact n7009_0_0j9
  · exact n7009_0_0j10
private theorem n7010_0_0j0 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t0
private theorem n7010_0_0j1 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t1
private theorem n7010_0_0j2 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t2
private theorem n7010_0_0j3 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t3
private theorem n7010_0_0j5 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t5
private theorem n7010_0_0j6 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7010_0_0v (fun _ => activeSpan131) n7010_0_0t6
private theorem n7010_0_0j7 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t7
private theorem n7010_0_0j8 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t8
private theorem n7010_0_0j9 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7010_0_0v (by simp) n7010_0_0t9
private theorem n7010_0_0j4 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7010_valid endpointValue7011_valid endpointPass7010_4
private theorem n7010_0_0j10 : SpanFeatureComponent (atomOwner ⟨7010,by decide⟩) 131 (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) (⟨2152219,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7010_valid endpointValue7011_valid endpointPass7010_10
theorem atomReplay7010 : Numerics.SpanFeatureBounds (atomOwner ⟨7010,by decide⟩) (atomSpan ⟨7010,by decide⟩) (atomLeft ⟨7010,by decide⟩) (atomRight ⟨7010,by decide⟩) := by
  have hs : atomSpan ⟨7010,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7010,by decide⟩ = (⟨29751848857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7010,by decide⟩ = (⟨2152219,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7010_0_0j0
  · exact n7010_0_0j1
  · exact n7010_0_0j2
  · exact n7010_0_0j3
  · exact n7010_0_0j4
  · exact n7010_0_0j5
  · exact n7010_0_0j6
  · exact n7010_0_0j7
  · exact n7010_0_0j8
  · exact n7010_0_0j9
  · exact n7010_0_0j10
private theorem n7011_0_0j0 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t0
private theorem n7011_0_0j1 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t1
private theorem n7011_0_0j2 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t2
private theorem n7011_0_0j3 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t3
private theorem n7011_0_0j5 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t5
private theorem n7011_0_0j6 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7011_0_0v (fun _ => activeSpan131) n7011_0_0t6
private theorem n7011_0_0j7 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t7
private theorem n7011_0_0j8 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t8
private theorem n7011_0_0j9 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7011_0_0v (by simp) n7011_0_0t9
private theorem n7011_0_0j4 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7011_valid endpointValue7012_valid endpointPass7011_4
private theorem n7011_0_0j10 : SpanFeatureComponent (atomOwner ⟨7011,by decide⟩) 131 (⟨2152219,3276800,by decide,by decide⟩ : ℚ) (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7011_valid endpointValue7012_valid endpointPass7011_10
theorem atomReplay7011 : Numerics.SpanFeatureBounds (atomOwner ⟨7011,by decide⟩) (atomSpan ⟨7011,by decide⟩) (atomLeft ⟨7011,by decide⟩) (atomRight ⟨7011,by decide⟩) := by
  have hs : atomSpan ⟨7011,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7011,by decide⟩ = (⟨2152219,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7011,by decide⟩ = (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7011_0_0j0
  · exact n7011_0_0j1
  · exact n7011_0_0j2
  · exact n7011_0_0j3
  · exact n7011_0_0j4
  · exact n7011_0_0j5
  · exact n7011_0_0j6
  · exact n7011_0_0j7
  · exact n7011_0_0j8
  · exact n7011_0_0j9
  · exact n7011_0_0j10
private theorem n7012_0_0j0 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t0
private theorem n7012_0_0j1 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t1
private theorem n7012_0_0j2 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t2
private theorem n7012_0_0j3 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t3
private theorem n7012_0_0j5 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t5
private theorem n7012_0_0j6 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7012_0_0v (fun _ => activeSpan131) n7012_0_0t6
private theorem n7012_0_0j7 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t7
private theorem n7012_0_0j8 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t8
private theorem n7012_0_0j9 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7012_0_0v (by simp) n7012_0_0t9
private theorem n7012_0_0j4 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7012_valid endpointValue7013_valid endpointPass7012_4
private theorem n7012_0_0j10 : SpanFeatureComponent (atomOwner ⟨7012,by decide⟩) 131 (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7012_valid endpointValue7013_valid endpointPass7012_10
theorem atomReplay7012 : Numerics.SpanFeatureBounds (atomOwner ⟨7012,by decide⟩) (atomSpan ⟨7012,by decide⟩) (atomLeft ⟨7012,by decide⟩) (atomRight ⟨7012,by decide⟩) := by
  have hs : atomSpan ⟨7012,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7012,by decide⟩ = (⟨29752702487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7012,by decide⟩ = (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7012_0_0j0
  · exact n7012_0_0j1
  · exact n7012_0_0j2
  · exact n7012_0_0j3
  · exact n7012_0_0j4
  · exact n7012_0_0j5
  · exact n7012_0_0j6
  · exact n7012_0_0j7
  · exact n7012_0_0j8
  · exact n7012_0_0j9
  · exact n7012_0_0j10
private theorem n7013_0_0j0 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t0
private theorem n7013_0_0j1 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t1
private theorem n7013_0_0j2 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t2
private theorem n7013_0_0j3 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t3
private theorem n7013_0_0j5 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t5
private theorem n7013_0_0j6 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7013_0_0v (fun _ => activeSpan131) n7013_0_0t6
private theorem n7013_0_0j7 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t7
private theorem n7013_0_0j8 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t8
private theorem n7013_0_0j9 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7013_0_0v (by simp) n7013_0_0t9
private theorem n7013_0_0j4 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7013_valid endpointValue7014_valid endpointPass7013_4
private theorem n7013_0_0j10 : SpanFeatureComponent (atomOwner ⟨7013,by decide⟩) 131 (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7013_valid endpointValue7014_valid endpointPass7013_10
theorem atomReplay7013 : Numerics.SpanFeatureBounds (atomOwner ⟨7013,by decide⟩) (atomSpan ⟨7013,by decide⟩) (atomLeft ⟨7013,by decide⟩) (atomRight ⟨7013,by decide⟩) := by
  have hs : atomSpan ⟨7013,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7013,by decide⟩ = (⟨3719141243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7013,by decide⟩ = (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7013_0_0j0
  · exact n7013_0_0j1
  · exact n7013_0_0j2
  · exact n7013_0_0j3
  · exact n7013_0_0j4
  · exact n7013_0_0j5
  · exact n7013_0_0j6
  · exact n7013_0_0j7
  · exact n7013_0_0j8
  · exact n7013_0_0j9
  · exact n7013_0_0j10
private theorem n7014_0_0j0 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t0
private theorem n7014_0_0j1 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t1
private theorem n7014_0_0j2 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t2
private theorem n7014_0_0j3 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t3
private theorem n7014_0_0j5 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t5
private theorem n7014_0_0j6 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7014_0_0v (fun _ => activeSpan131) n7014_0_0t6
private theorem n7014_0_0j7 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t7
private theorem n7014_0_0j8 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t8
private theorem n7014_0_0j9 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7014_0_0v (by simp) n7014_0_0t9
private theorem n7014_0_0j4 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7014_valid endpointValue7015_valid endpointPass7014_4
private theorem n7014_0_0j10 : SpanFeatureComponent (atomOwner ⟨7014,by decide⟩) 131 (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) (⟨464906033,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7014_valid endpointValue7015_valid endpointPass7014_10
theorem atomReplay7014 : Numerics.SpanFeatureBounds (atomOwner ⟨7014,by decide⟩) (atomSpan ⟨7014,by decide⟩) (atomLeft ⟨7014,by decide⟩) (atomRight ⟨7014,by decide⟩) := by
  have hs : atomSpan ⟨7014,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7014,by decide⟩ = (⟨1101983623,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7014,by decide⟩ = (⟨464906033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7014_0_0j0
  · exact n7014_0_0j1
  · exact n7014_0_0j2
  · exact n7014_0_0j3
  · exact n7014_0_0j4
  · exact n7014_0_0j5
  · exact n7014_0_0j6
  · exact n7014_0_0j7
  · exact n7014_0_0j8
  · exact n7014_0_0j9
  · exact n7014_0_0j10
private theorem n7015_0_0j0 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t0
private theorem n7015_0_0j1 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t1
private theorem n7015_0_0j2 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t2
private theorem n7015_0_0j3 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t3
private theorem n7015_0_0j5 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t5
private theorem n7015_0_0j6 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7015_0_0v (fun _ => activeSpan131) n7015_0_0t6
private theorem n7015_0_0j7 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t7
private theorem n7015_0_0j8 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t8
private theorem n7015_0_0j9 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7015_0_0v (by simp) n7015_0_0t9
private theorem n7015_0_0j4 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7015_valid endpointValue7016_valid endpointPass7015_4
private theorem n7015_0_0j10 : SpanFeatureComponent (atomOwner ⟨7015,by decide⟩) 131 (⟨464906033,707788800,by decide,by decide⟩ : ℚ) (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7015_valid endpointValue7016_valid endpointPass7015_10
theorem atomReplay7015 : Numerics.SpanFeatureBounds (atomOwner ⟨7015,by decide⟩) (atomSpan ⟨7015,by decide⟩) (atomLeft ⟨7015,by decide⟩) (atomRight ⟨7015,by decide⟩) := by
  have hs : atomSpan ⟨7015,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7015,by decide⟩ = (⟨464906033,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7015,by decide⟩ = (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7015_0_0j0
  · exact n7015_0_0j1
  · exact n7015_0_0j2
  · exact n7015_0_0j3
  · exact n7015_0_0j4
  · exact n7015_0_0j5
  · exact n7015_0_0j6
  · exact n7015_0_0j7
  · exact n7015_0_0j8
  · exact n7015_0_0j9
  · exact n7015_0_0j10
private theorem n7016_0_0j0 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t0
private theorem n7016_0_0j1 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t1
private theorem n7016_0_0j2 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t2
private theorem n7016_0_0j3 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t3
private theorem n7016_0_0j5 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t5
private theorem n7016_0_0j6 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7016_0_0v (fun _ => activeSpan131) n7016_0_0t6
private theorem n7016_0_0j7 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t7
private theorem n7016_0_0j8 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t8
private theorem n7016_0_0j9 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7016_0_0v (by simp) n7016_0_0t9
private theorem n7016_0_0j4 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7016_valid endpointValue7017_valid endpointPass7016_4
private theorem n7016_0_0j10 : SpanFeatureComponent (atomOwner ⟨7016,by decide⟩) 131 (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) (⟨137753907,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7016_valid endpointValue7017_valid endpointPass7016_10
theorem atomReplay7016 : Numerics.SpanFeatureBounds (atomOwner ⟨7016,by decide⟩) (atomSpan ⟨7016,by decide⟩) (atomLeft ⟨7016,by decide⟩) (atomRight ⟨7016,by decide⟩) := by
  have hs : atomSpan ⟨7016,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7016,by decide⟩ = (⟨29754414811,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7016,by decide⟩ = (⟨137753907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7016_0_0j0
  · exact n7016_0_0j1
  · exact n7016_0_0j2
  · exact n7016_0_0j3
  · exact n7016_0_0j4
  · exact n7016_0_0j5
  · exact n7016_0_0j6
  · exact n7016_0_0j7
  · exact n7016_0_0j8
  · exact n7016_0_0j9
  · exact n7016_0_0j10
private theorem n7017_0_0j0 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t0
private theorem n7017_0_0j1 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t1
private theorem n7017_0_0j2 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t2
private theorem n7017_0_0j3 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t3
private theorem n7017_0_0j5 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t5
private theorem n7017_0_0j6 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7017_0_0v (fun _ => activeSpan131) n7017_0_0t6
private theorem n7017_0_0j7 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t7
private theorem n7017_0_0j8 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t8
private theorem n7017_0_0j9 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7017_0_0v (by simp) n7017_0_0t9
private theorem n7017_0_0j4 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7017_valid endpointValue7018_valid endpointPass7017_4
private theorem n7017_0_0j10 : SpanFeatureComponent (atomOwner ⟨7017,by decide⟩) 131 (⟨137753907,209715200,by decide,by decide⟩ : ℚ) (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7017_valid endpointValue7018_valid endpointPass7017_10
theorem atomReplay7017 : Numerics.SpanFeatureBounds (atomOwner ⟨7017,by decide⟩) (atomSpan ⟨7017,by decide⟩) (atomLeft ⟨7017,by decide⟩) (atomRight ⟨7017,by decide⟩) := by
  have hs : atomSpan ⟨7017,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7017,by decide⟩ = (⟨137753907,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7017,by decide⟩ = (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7017_0_0j0
  · exact n7017_0_0j1
  · exact n7017_0_0j2
  · exact n7017_0_0j3
  · exact n7017_0_0j4
  · exact n7017_0_0j5
  · exact n7017_0_0j6
  · exact n7017_0_0j7
  · exact n7017_0_0j8
  · exact n7017_0_0j9
  · exact n7017_0_0j10
private theorem n7018_0_0j0 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t0
private theorem n7018_0_0j1 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t1
private theorem n7018_0_0j2 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t2
private theorem n7018_0_0j3 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t3
private theorem n7018_0_0j5 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t5
private theorem n7018_0_0j6 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7018_0_0v (fun _ => activeSpan131) n7018_0_0t6
private theorem n7018_0_0j7 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t7
private theorem n7018_0_0j8 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t8
private theorem n7018_0_0j9 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7018_0_0v (by simp) n7018_0_0t9
private theorem n7018_0_0j4 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7018_valid endpointValue7019_valid endpointPass7018_4
private theorem n7018_0_0j10 : SpanFeatureComponent (atomOwner ⟨7018,by decide⟩) 131 (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) (⟨113509,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7018_valid endpointValue7019_valid endpointPass7018_10
theorem atomReplay7018 : Numerics.SpanFeatureBounds (atomOwner ⟨7018,by decide⟩) (atomSpan ⟨7018,by decide⟩) (atomLeft ⟨7018,by decide⟩) (atomRight ⟨7018,by decide⟩) := by
  have hs : atomSpan ⟨7018,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7018,by decide⟩ = (⟨29755273409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7018,by decide⟩ = (⟨113509,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7018_0_0j0
  · exact n7018_0_0j1
  · exact n7018_0_0j2
  · exact n7018_0_0j3
  · exact n7018_0_0j4
  · exact n7018_0_0j5
  · exact n7018_0_0j6
  · exact n7018_0_0j7
  · exact n7018_0_0j8
  · exact n7018_0_0j9
  · exact n7018_0_0j10
private theorem n7019_0_0j0 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t0
private theorem n7019_0_0j1 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t1
private theorem n7019_0_0j2 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t2
private theorem n7019_0_0j3 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t3
private theorem n7019_0_0j5 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t5
private theorem n7019_0_0j6 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7019_0_0v (fun _ => activeSpan131) n7019_0_0t6
private theorem n7019_0_0j7 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t7
private theorem n7019_0_0j8 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t8
private theorem n7019_0_0j9 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7019_0_0v (by simp) n7019_0_0t9
private theorem n7019_0_0j4 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7019_valid endpointValue7020_valid endpointPass7019_4
private theorem n7019_0_0j10 : SpanFeatureComponent (atomOwner ⟨7019,by decide⟩) 131 (⟨113509,172800,by decide,by decide⟩ : ℚ) (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7019_valid endpointValue7020_valid endpointPass7019_10
theorem atomReplay7019 : Numerics.SpanFeatureBounds (atomOwner ⟨7019,by decide⟩) (atomSpan ⟨7019,by decide⟩) (atomLeft ⟨7019,by decide⟩) (atomRight ⟨7019,by decide⟩) := by
  have hs : atomSpan ⟨7019,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7019,by decide⟩ = (⟨113509,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7019,by decide⟩ = (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7019_0_0j0
  · exact n7019_0_0j1
  · exact n7019_0_0j2
  · exact n7019_0_0j3
  · exact n7019_0_0j4
  · exact n7019_0_0j5
  · exact n7019_0_0j6
  · exact n7019_0_0j7
  · exact n7019_0_0j8
  · exact n7019_0_0j9
  · exact n7019_0_0j10
private theorem n7020_0_0j0 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t0
private theorem n7020_0_0j1 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t1
private theorem n7020_0_0j2 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t2
private theorem n7020_0_0j3 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t3
private theorem n7020_0_0j5 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t5
private theorem n7020_0_0j6 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7020_0_0v (fun _ => activeSpan131) n7020_0_0t6
private theorem n7020_0_0j7 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t7
private theorem n7020_0_0j8 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t8
private theorem n7020_0_0j9 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7020_0_0v (by simp) n7020_0_0t9
private theorem n7020_0_0j4 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7020_valid endpointValue7021_valid endpointPass7020_4
private theorem n7020_0_0j10 : SpanFeatureComponent (atomOwner ⟨7020,by decide⟩) 131 (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7020_valid endpointValue7021_valid endpointPass7020_10
theorem atomReplay7020 : Numerics.SpanFeatureBounds (atomOwner ⟨7020,by decide⟩) (atomSpan ⟨7020,by decide⟩) (atomLeft ⟨7020,by decide⟩) (atomRight ⟨7020,by decide⟩) := by
  have hs : atomSpan ⟨7020,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7020,by decide⟩ = (⟨1102079021,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7020,by decide⟩ = (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7020_0_0j0
  · exact n7020_0_0j1
  · exact n7020_0_0j2
  · exact n7020_0_0j3
  · exact n7020_0_0j4
  · exact n7020_0_0j5
  · exact n7020_0_0j6
  · exact n7020_0_0j7
  · exact n7020_0_0j8
  · exact n7020_0_0j9
  · exact n7020_0_0j10
private theorem n7021_0_0j0 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t0
private theorem n7021_0_0j1 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t1
private theorem n7021_0_0j2 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t2
private theorem n7021_0_0j3 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t3
private theorem n7021_0_0j5 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t5
private theorem n7021_0_0j6 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7021_0_0v (fun _ => activeSpan131) n7021_0_0t6
private theorem n7021_0_0j7 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t7
private theorem n7021_0_0j8 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t8
private theorem n7021_0_0j9 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7021_0_0v (by simp) n7021_0_0t9
private theorem n7021_0_0j4 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7021_valid endpointValue7022_valid endpointPass7021_4
private theorem n7021_0_0j10 : SpanFeatureComponent (atomOwner ⟨7021,by decide⟩) 131 (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7021_valid endpointValue7022_valid endpointPass7021_10
theorem atomReplay7021 : Numerics.SpanFeatureBounds (atomOwner ⟨7021,by decide⟩) (atomSpan ⟨7021,by decide⟩) (atomLeft ⟨7021,by decide⟩) (atomRight ⟨7021,by decide⟩) := by
  have hs : atomSpan ⟨7021,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7021,by decide⟩ = (⟨3719570527,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7021,by decide⟩ = (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7021_0_0j0
  · exact n7021_0_0j1
  · exact n7021_0_0j2
  · exact n7021_0_0j3
  · exact n7021_0_0j4
  · exact n7021_0_0j5
  · exact n7021_0_0j6
  · exact n7021_0_0j7
  · exact n7021_0_0j8
  · exact n7021_0_0j9
  · exact n7021_0_0j10
private theorem n7022_0_0j0 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t0
private theorem n7022_0_0j1 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t1
private theorem n7022_0_0j2 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t2
private theorem n7022_0_0j3 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t3
private theorem n7022_0_0j5 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t5
private theorem n7022_0_0j6 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7022_0_0v (fun _ => activeSpan131) n7022_0_0t6
private theorem n7022_0_0j7 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t7
private theorem n7022_0_0j8 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t8
private theorem n7022_0_0j9 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7022_0_0v (by simp) n7022_0_0t9
private theorem n7022_0_0j4 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7022_valid endpointValue7023_valid endpointPass7022_4
private theorem n7022_0_0j10 : SpanFeatureComponent (atomOwner ⟨7022,by decide⟩) 131 (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) (⟨17220733,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7022_valid endpointValue7023_valid endpointPass7022_10
theorem atomReplay7022 : Numerics.SpanFeatureBounds (atomOwner ⟨7022,by decide⟩) (atomSpan ⟨7022,by decide⟩) (atomLeft ⟨7022,by decide⟩) (atomRight ⟨7022,by decide⟩) := by
  have hs : atomSpan ⟨7022,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7022,by decide⟩ = (⟨29756995237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7022,by decide⟩ = (⟨17220733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7022_0_0j0
  · exact n7022_0_0j1
  · exact n7022_0_0j2
  · exact n7022_0_0j3
  · exact n7022_0_0j4
  · exact n7022_0_0j5
  · exact n7022_0_0j6
  · exact n7022_0_0j7
  · exact n7022_0_0j8
  · exact n7022_0_0j9
  · exact n7022_0_0j10
private theorem n7023_0_0j0 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t0
private theorem n7023_0_0j1 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t1
private theorem n7023_0_0j2 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t2
private theorem n7023_0_0j3 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t3
private theorem n7023_0_0j5 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t5
private theorem n7023_0_0j6 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7023_0_0v (fun _ => activeSpan131) n7023_0_0t6
private theorem n7023_0_0j7 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t7
private theorem n7023_0_0j8 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t8
private theorem n7023_0_0j9 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7023_0_0v (by simp) n7023_0_0t9
private theorem n7023_0_0j4 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7023_valid endpointValue7024_valid endpointPass7023_4
private theorem n7023_0_0j10 : SpanFeatureComponent (atomOwner ⟨7023,by decide⟩) 131 (⟨17220733,26214400,by decide,by decide⟩ : ℚ) (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7023_valid endpointValue7024_valid endpointPass7023_10
theorem atomReplay7023 : Numerics.SpanFeatureBounds (atomOwner ⟨7023,by decide⟩) (atomSpan ⟨7023,by decide⟩) (atomLeft ⟨7023,by decide⟩) (atomRight ⟨7023,by decide⟩) := by
  have hs : atomSpan ⟨7023,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7023,by decide⟩ = (⟨17220733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7023,by decide⟩ = (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7023_0_0j0
  · exact n7023_0_0j1
  · exact n7023_0_0j2
  · exact n7023_0_0j3
  · exact n7023_0_0j4
  · exact n7023_0_0j5
  · exact n7023_0_0j6
  · exact n7023_0_0j7
  · exact n7023_0_0j8
  · exact n7023_0_0j9
  · exact n7023_0_0j10
private theorem n7024_0_0j0 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t0
private theorem n7024_0_0j1 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t1
private theorem n7024_0_0j2 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t2
private theorem n7024_0_0j3 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t3
private theorem n7024_0_0j5 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t5
private theorem n7024_0_0j6 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7024_0_0v (fun _ => activeSpan131) n7024_0_0t6
private theorem n7024_0_0j7 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t7
private theorem n7024_0_0j8 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t8
private theorem n7024_0_0j9 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7024_0_0v (by simp) n7024_0_0t9
private theorem n7024_0_0j4 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7024_valid endpointValue7025_valid endpointPass7024_4
private theorem n7024_0_0j10 : SpanFeatureComponent (atomOwner ⟨7024,by decide⟩) 131 (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7024_valid endpointValue7025_valid endpointPass7024_10
theorem atomReplay7024 : Numerics.SpanFeatureBounds (atomOwner ⟨7024,by decide⟩) (atomSpan ⟨7024,by decide⟩) (atomLeft ⟨7024,by decide⟩) (atomRight ⟨7024,by decide⟩) := by
  have hs : atomSpan ⟨7024,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7024,by decide⟩ = (⟨29757858371,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7024,by decide⟩ = (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7024_0_0j0
  · exact n7024_0_0j1
  · exact n7024_0_0j2
  · exact n7024_0_0j3
  · exact n7024_0_0j4
  · exact n7024_0_0j5
  · exact n7024_0_0j6
  · exact n7024_0_0j7
  · exact n7024_0_0j8
  · exact n7024_0_0j9
  · exact n7024_0_0j10
private theorem n7025_0_0j0 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t0
private theorem n7025_0_0j1 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t1
private theorem n7025_0_0j2 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t2
private theorem n7025_0_0j3 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t3
private theorem n7025_0_0j5 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t5
private theorem n7025_0_0j6 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7025_0_0v (fun _ => activeSpan131) n7025_0_0t6
private theorem n7025_0_0j7 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t7
private theorem n7025_0_0j8 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t8
private theorem n7025_0_0j9 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7025_0_0v (by simp) n7025_0_0t9
private theorem n7025_0_0j4 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7025_valid endpointValue7026_valid endpointPass7025_4
private theorem n7025_0_0j10 : SpanFeatureComponent (atomOwner ⟨7025,by decide⟩) 131 (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7025_valid endpointValue7026_valid endpointPass7025_10
theorem atomReplay7025 : Numerics.SpanFeatureBounds (atomOwner ⟨7025,by decide⟩) (atomSpan ⟨7025,by decide⟩) (atomLeft ⟨7025,by decide⟩) (atomRight ⟨7025,by decide⟩) := by
  have hs : atomSpan ⟨7025,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7025,by decide⟩ = (⟨3719786309,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7025,by decide⟩ = (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7025_0_0j0
  · exact n7025_0_0j1
  · exact n7025_0_0j2
  · exact n7025_0_0j3
  · exact n7025_0_0j4
  · exact n7025_0_0j5
  · exact n7025_0_0j6
  · exact n7025_0_0j7
  · exact n7025_0_0j8
  · exact n7025_0_0j9
  · exact n7025_0_0j10
private theorem n7026_0_0j0 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t0
private theorem n7026_0_0j1 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t1
private theorem n7026_0_0j2 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t2
private theorem n7026_0_0j3 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t3
private theorem n7026_0_0j5 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t5
private theorem n7026_0_0j6 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7026_0_0v (fun _ => activeSpan131) n7026_0_0t6
private theorem n7026_0_0j7 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t7
private theorem n7026_0_0j8 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t8
private theorem n7026_0_0j9 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7026_0_0v (by simp) n7026_0_0t9
private theorem n7026_0_0j4 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7026_valid endpointValue7027_valid endpointPass7026_4
private theorem n7026_0_0j10 : SpanFeatureComponent (atomOwner ⟨7026,by decide⟩) 131 (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) (⟨58123351,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7026_valid endpointValue7027_valid endpointPass7026_10
theorem atomReplay7026 : Numerics.SpanFeatureBounds (atomOwner ⟨7026,by decide⟩) (atomSpan ⟨7026,by decide⟩) (atomLeft ⟨7026,by decide⟩) (atomRight ⟨7026,by decide⟩) := by
  have hs : atomSpan ⟨7026,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7026,by decide⟩ = (⟨1102174923,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7026,by decide⟩ = (⟨58123351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7026_0_0j0
  · exact n7026_0_0j1
  · exact n7026_0_0j2
  · exact n7026_0_0j3
  · exact n7026_0_0j4
  · exact n7026_0_0j5
  · exact n7026_0_0j6
  · exact n7026_0_0j7
  · exact n7026_0_0j8
  · exact n7026_0_0j9
  · exact n7026_0_0j10
private theorem n7027_0_0j0 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t0
private theorem n7027_0_0j1 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t1
private theorem n7027_0_0j2 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t2
private theorem n7027_0_0j3 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t3
private theorem n7027_0_0j5 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t5
private theorem n7027_0_0j6 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7027_0_0v (fun _ => activeSpan131) n7027_0_0t6
private theorem n7027_0_0j7 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t7
private theorem n7027_0_0j8 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t8
private theorem n7027_0_0j9 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7027_0_0v (by simp) n7027_0_0t9
private theorem n7027_0_0j4 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7027_valid endpointValue7028_valid endpointPass7027_4
private theorem n7027_0_0j10 : SpanFeatureComponent (atomOwner ⟨7027,by decide⟩) 131 (⟨58123351,88473600,by decide,by decide⟩ : ℚ) (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7027_valid endpointValue7028_valid endpointPass7027_10
theorem atomReplay7027 : Numerics.SpanFeatureBounds (atomOwner ⟨7027,by decide⟩) (atomSpan ⟨7027,by decide⟩) (atomLeft ⟨7027,by decide⟩) (atomRight ⟨7027,by decide⟩) := by
  have hs : atomSpan ⟨7027,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7027,by decide⟩ = (⟨58123351,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7027,by decide⟩ = (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7027_0_0j0
  · exact n7027_0_0j1
  · exact n7027_0_0j2
  · exact n7027_0_0j3
  · exact n7027_0_0j4
  · exact n7027_0_0j5
  · exact n7027_0_0j6
  · exact n7027_0_0j7
  · exact n7027_0_0j8
  · exact n7027_0_0j9
  · exact n7027_0_0j10
private theorem n7028_0_0j0 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t0
private theorem n7028_0_0j1 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t1
private theorem n7028_0_0j2 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t2
private theorem n7028_0_0j3 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t3
private theorem n7028_0_0j5 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t5
private theorem n7028_0_0j6 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7028_0_0v (fun _ => activeSpan131) n7028_0_0t6
private theorem n7028_0_0j7 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t7
private theorem n7028_0_0j8 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t8
private theorem n7028_0_0j9 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7028_0_0v (by simp) n7028_0_0t9
private theorem n7028_0_0j4 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7028_valid endpointValue7029_valid endpointPass7028_4
private theorem n7028_0_0j10 : SpanFeatureComponent (atomOwner ⟨7028,by decide⟩) 131 (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) (⟨137777881,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7028_valid endpointValue7029_valid endpointPass7028_10
theorem atomReplay7028 : Numerics.SpanFeatureBounds (atomOwner ⟨7028,by decide⟩) (atomSpan ⟨7028,by decide⟩) (atomLeft ⟨7028,by decide⟩) (atomRight ⟨7028,by decide⟩) := by
  have hs : atomSpan ⟨7028,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7028,by decide⟩ = (⟨29759588839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7028,by decide⟩ = (⟨137777881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7028_0_0j0
  · exact n7028_0_0j1
  · exact n7028_0_0j2
  · exact n7028_0_0j3
  · exact n7028_0_0j4
  · exact n7028_0_0j5
  · exact n7028_0_0j6
  · exact n7028_0_0j7
  · exact n7028_0_0j8
  · exact n7028_0_0j9
  · exact n7028_0_0j10
private theorem n7029_0_0j0 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t0
private theorem n7029_0_0j1 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t1
private theorem n7029_0_0j2 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t2
private theorem n7029_0_0j3 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t3
private theorem n7029_0_0j5 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t5
private theorem n7029_0_0j6 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7029_0_0v (fun _ => activeSpan131) n7029_0_0t6
private theorem n7029_0_0j7 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t7
private theorem n7029_0_0j8 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t8
private theorem n7029_0_0j9 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7029_0_0v (by simp) n7029_0_0t9
private theorem n7029_0_0j4 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7029_valid endpointValue7030_valid endpointPass7029_4
private theorem n7029_0_0j10 : SpanFeatureComponent (atomOwner ⟨7029,by decide⟩) 131 (⟨137777881,209715200,by decide,by decide⟩ : ℚ) (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7029_valid endpointValue7030_valid endpointPass7029_10
theorem atomReplay7029 : Numerics.SpanFeatureBounds (atomOwner ⟨7029,by decide⟩) (atomSpan ⟨7029,by decide⟩) (atomLeft ⟨7029,by decide⟩) (atomRight ⟨7029,by decide⟩) := by
  have hs : atomSpan ⟨7029,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7029,by decide⟩ = (⟨137777881,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7029,by decide⟩ = (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7029_0_0j0
  · exact n7029_0_0j1
  · exact n7029_0_0j2
  · exact n7029_0_0j3
  · exact n7029_0_0j4
  · exact n7029_0_0j5
  · exact n7029_0_0j6
  · exact n7029_0_0j7
  · exact n7029_0_0j8
  · exact n7029_0_0j9
  · exact n7029_0_0j10
private theorem n7030_0_0j0 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t0
private theorem n7030_0_0j1 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t1
private theorem n7030_0_0j2 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t2
private theorem n7030_0_0j3 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t3
private theorem n7030_0_0j5 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t5
private theorem n7030_0_0j6 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7030_0_0v (fun _ => activeSpan131) n7030_0_0t6
private theorem n7030_0_0j7 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t7
private theorem n7030_0_0j8 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t8
private theorem n7030_0_0j9 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7030_0_0v (by simp) n7030_0_0t9
private theorem n7030_0_0j4 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7030_valid endpointValue7031_valid endpointPass7030_4
private theorem n7030_0_0j10 : SpanFeatureComponent (atomOwner ⟨7030,by decide⟩) 131 (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) (⟨465013909,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7030_valid endpointValue7031_valid endpointPass7030_10
theorem atomReplay7030 : Numerics.SpanFeatureBounds (atomOwner ⟨7030,by decide⟩) (atomSpan ⟨7030,by decide⟩) (atomLeft ⟨7030,by decide⟩) (atomRight ⟨7030,by decide⟩) := by
  have hs : atomSpan ⟨7030,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7030,by decide⟩ = (⟨29760456077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7030,by decide⟩ = (⟨465013909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7030_0_0j0
  · exact n7030_0_0j1
  · exact n7030_0_0j2
  · exact n7030_0_0j3
  · exact n7030_0_0j4
  · exact n7030_0_0j5
  · exact n7030_0_0j6
  · exact n7030_0_0j7
  · exact n7030_0_0j8
  · exact n7030_0_0j9
  · exact n7030_0_0j10
private theorem n7031_0_0j0 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t0
private theorem n7031_0_0j1 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t1
private theorem n7031_0_0j2 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t2
private theorem n7031_0_0j3 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t3
private theorem n7031_0_0j5 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t5
private theorem n7031_0_0j6 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7031_0_0v (fun _ => activeSpan131) n7031_0_0t6
private theorem n7031_0_0j7 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t7
private theorem n7031_0_0j8 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t8
private theorem n7031_0_0j9 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7031_0_0v (by simp) n7031_0_0t9
private theorem n7031_0_0j4 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7031_valid endpointValue7032_valid endpointPass7031_4
private theorem n7031_0_0j10 : SpanFeatureComponent (atomOwner ⟨7031,by decide⟩) 131 (⟨465013909,707788800,by decide,by decide⟩ : ℚ) (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7031_valid endpointValue7032_valid endpointPass7031_10
theorem atomReplay7031 : Numerics.SpanFeatureBounds (atomOwner ⟨7031,by decide⟩) (atomSpan ⟨7031,by decide⟩) (atomLeft ⟨7031,by decide⟩) (atomRight ⟨7031,by decide⟩) := by
  have hs : atomSpan ⟨7031,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7031,by decide⟩ = (⟨465013909,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7031,by decide⟩ = (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7031_0_0j0
  · exact n7031_0_0j1
  · exact n7031_0_0j2
  · exact n7031_0_0j3
  · exact n7031_0_0j4
  · exact n7031_0_0j5
  · exact n7031_0_0j6
  · exact n7031_0_0j7
  · exact n7031_0_0j8
  · exact n7031_0_0j9
  · exact n7031_0_0j10
private theorem n7032_0_0j0 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t0
private theorem n7032_0_0j1 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t1
private theorem n7032_0_0j2 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t2
private theorem n7032_0_0j3 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t3
private theorem n7032_0_0j5 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t5
private theorem n7032_0_0j6 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7032_0_0v (fun _ => activeSpan131) n7032_0_0t6
private theorem n7032_0_0j7 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t7
private theorem n7032_0_0j8 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t8
private theorem n7032_0_0j9 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7032_0_0v (by simp) n7032_0_0t9
private theorem n7032_0_0j4 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7032_valid endpointValue7033_valid endpointPass7032_4
private theorem n7032_0_0j10 : SpanFeatureComponent (atomOwner ⟨7032,by decide⟩) 131 (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7032_valid endpointValue7033_valid endpointPass7032_10
theorem atomReplay7032 : Numerics.SpanFeatureBounds (atomOwner ⟨7032,by decide⟩) (atomSpan ⟨7032,by decide⟩) (atomLeft ⟨7032,by decide⟩) (atomRight ⟨7032,by decide⟩) := by
  have hs : atomSpan ⟨7032,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7032,by decide⟩ = (⟨1102271281,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7032,by decide⟩ = (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7032_0_0j0
  · exact n7032_0_0j1
  · exact n7032_0_0j2
  · exact n7032_0_0j3
  · exact n7032_0_0j4
  · exact n7032_0_0j5
  · exact n7032_0_0j6
  · exact n7032_0_0j7
  · exact n7032_0_0j8
  · exact n7032_0_0j9
  · exact n7032_0_0j10
private theorem n7033_0_0j0 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t0
private theorem n7033_0_0j1 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t1
private theorem n7033_0_0j2 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t2
private theorem n7033_0_0j3 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t3
private theorem n7033_0_0j5 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t5
private theorem n7033_0_0j6 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7033_0_0v (fun _ => activeSpan131) n7033_0_0t6
private theorem n7033_0_0j7 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t7
private theorem n7033_0_0j8 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t8
private theorem n7033_0_0j9 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7033_0_0v (by simp) n7033_0_0t9
private theorem n7033_0_0j4 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7033_valid endpointValue7034_valid endpointPass7033_4
private theorem n7033_0_0j10 : SpanFeatureComponent (atomOwner ⟨7033,by decide⟩) 131 (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7033_valid endpointValue7034_valid endpointPass7033_10
theorem atomReplay7033 : Numerics.SpanFeatureBounds (atomOwner ⟨7033,by decide⟩) (atomSpan ⟨7033,by decide⟩) (atomLeft ⟨7033,by decide⟩) (atomRight ⟨7033,by decide⟩) := by
  have hs : atomSpan ⟨7033,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7033,by decide⟩ = (⟨3720219913,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7033,by decide⟩ = (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7033_0_0j0
  · exact n7033_0_0j1
  · exact n7033_0_0j2
  · exact n7033_0_0j3
  · exact n7033_0_0j4
  · exact n7033_0_0j5
  · exact n7033_0_0j6
  · exact n7033_0_0j7
  · exact n7033_0_0j8
  · exact n7033_0_0j9
  · exact n7033_0_0j10
private theorem n7034_0_0j0 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t0
private theorem n7034_0_0j1 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t1
private theorem n7034_0_0j2 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t2
private theorem n7034_0_0j3 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t3
private theorem n7034_0_0j5 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t5
private theorem n7034_0_0j6 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7034_0_0v (fun _ => activeSpan131) n7034_0_0t6
private theorem n7034_0_0j7 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t7
private theorem n7034_0_0j8 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t8
private theorem n7034_0_0j9 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7034_0_0v (by simp) n7034_0_0t9
private theorem n7034_0_0j4 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7034_valid endpointValue7035_valid endpointPass7034_4
private theorem n7034_0_0j10 : SpanFeatureComponent (atomOwner ⟨7034,by decide⟩) 131 (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) (⟨269121,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7034_valid endpointValue7035_valid endpointPass7034_10
theorem atomReplay7034 : Numerics.SpanFeatureBounds (atomOwner ⟨7034,by decide⟩) (atomSpan ⟨7034,by decide⟩) (atomLeft ⟨7034,by decide⟩) (atomRight ⟨7034,by decide⟩) := by
  have hs : atomSpan ⟨7034,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7034,by decide⟩ = (⟨29762194321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7034,by decide⟩ = (⟨269121,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7034_0_0j0
  · exact n7034_0_0j1
  · exact n7034_0_0j2
  · exact n7034_0_0j3
  · exact n7034_0_0j4
  · exact n7034_0_0j5
  · exact n7034_0_0j6
  · exact n7034_0_0j7
  · exact n7034_0_0j8
  · exact n7034_0_0j9
  · exact n7034_0_0j10
private theorem n7035_0_0j0 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t0
private theorem n7035_0_0j1 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t1
private theorem n7035_0_0j2 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t2
private theorem n7035_0_0j3 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t3
private theorem n7035_0_0j5 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t5
private theorem n7035_0_0j6 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7035_0_0v (fun _ => activeSpan131) n7035_0_0t6
private theorem n7035_0_0j7 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t7
private theorem n7035_0_0j8 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t8
private theorem n7035_0_0j9 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7035_0_0v (by simp) n7035_0_0t9
private theorem n7035_0_0j4 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7035_valid endpointValue7036_valid endpointPass7035_4
private theorem n7035_0_0j10 : SpanFeatureComponent (atomOwner ⟨7035,by decide⟩) 131 (⟨269121,409600,by decide,by decide⟩ : ℚ) (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7035_valid endpointValue7036_valid endpointPass7035_10
theorem atomReplay7035 : Numerics.SpanFeatureBounds (atomOwner ⟨7035,by decide⟩) (atomSpan ⟨7035,by decide⟩) (atomLeft ⟨7035,by decide⟩) (atomRight ⟨7035,by decide⟩) := by
  have hs : atomSpan ⟨7035,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7035,by decide⟩ = (⟨269121,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7035,by decide⟩ = (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7035_0_0j0
  · exact n7035_0_0j1
  · exact n7035_0_0j2
  · exact n7035_0_0j3
  · exact n7035_0_0j4
  · exact n7035_0_0j5
  · exact n7035_0_0j6
  · exact n7035_0_0j7
  · exact n7035_0_0j8
  · exact n7035_0_0j9
  · exact n7035_0_0j10
private theorem n7036_0_0j0 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t0
private theorem n7036_0_0j1 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t1
private theorem n7036_0_0j2 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t2
private theorem n7036_0_0j3 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t3
private theorem n7036_0_0j5 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t5
private theorem n7036_0_0j6 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7036_0_0v (fun _ => activeSpan131) n7036_0_0t6
private theorem n7036_0_0j7 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t7
private theorem n7036_0_0j8 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t8
private theorem n7036_0_0j9 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7036_0_0v (by simp) n7036_0_0t9
private theorem n7036_0_0j4 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7036_valid endpointValue7037_valid endpointPass7036_4
private theorem n7036_0_0j10 : SpanFeatureComponent (atomOwner ⟨7036,by decide⟩) 131 (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7036_valid endpointValue7037_valid endpointPass7036_10
theorem atomReplay7036 : Numerics.SpanFeatureBounds (atomOwner ⟨7036,by decide⟩) (atomSpan ⟨7036,by decide⟩) (atomLeft ⟨7036,by decide⟩) (atomRight ⟨7036,by decide⟩) := by
  have hs : atomSpan ⟨7036,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7036,by decide⟩ = (⟨29763065231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7036,by decide⟩ = (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7036_0_0j0
  · exact n7036_0_0j1
  · exact n7036_0_0j2
  · exact n7036_0_0j3
  · exact n7036_0_0j4
  · exact n7036_0_0j5
  · exact n7036_0_0j6
  · exact n7036_0_0j7
  · exact n7036_0_0j8
  · exact n7036_0_0j9
  · exact n7036_0_0j10
private theorem n7037_0_0j0 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t0
private theorem n7037_0_0j1 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t1
private theorem n7037_0_0j2 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t2
private theorem n7037_0_0j3 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t3
private theorem n7037_0_0j5 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t5
private theorem n7037_0_0j6 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7037_0_0v (fun _ => activeSpan131) n7037_0_0t6
private theorem n7037_0_0j7 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t7
private theorem n7037_0_0j8 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t8
private theorem n7037_0_0j9 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7037_0_0v (by simp) n7037_0_0t9
private theorem n7037_0_0j4 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7037_valid endpointValue7038_valid endpointPass7037_4
private theorem n7037_0_0j10 : SpanFeatureComponent (atomOwner ⟨7037,by decide⟩) 131 (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7037_valid endpointValue7038_valid endpointPass7037_10
theorem atomReplay7037 : Numerics.SpanFeatureBounds (atomOwner ⟨7037,by decide⟩) (atomSpan ⟨7037,by decide⟩) (atomLeft ⟨7037,by decide⟩) (atomRight ⟨7037,by decide⟩) := by
  have hs : atomSpan ⟨7037,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7037,by decide⟩ = (⟨3720437639,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7037,by decide⟩ = (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7037_0_0j0
  · exact n7037_0_0j1
  · exact n7037_0_0j2
  · exact n7037_0_0j3
  · exact n7037_0_0j4
  · exact n7037_0_0j5
  · exact n7037_0_0j6
  · exact n7037_0_0j7
  · exact n7037_0_0j8
  · exact n7037_0_0j9
  · exact n7037_0_0j10
private theorem n7038_0_0j0 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t0
private theorem n7038_0_0j1 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t1
private theorem n7038_0_0j2 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t2
private theorem n7038_0_0j3 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t3
private theorem n7038_0_0j5 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t5
private theorem n7038_0_0j6 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7038_0_0v (fun _ => activeSpan131) n7038_0_0t6
private theorem n7038_0_0j7 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t7
private theorem n7038_0_0j8 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t8
private theorem n7038_0_0j9 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7038_0_0v (by simp) n7038_0_0t9
private theorem n7038_0_0j4 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7038_valid endpointValue7039_valid endpointPass7038_4
private theorem n7038_0_0j10 : SpanFeatureComponent (atomOwner ⟨7038,by decide⟩) 131 (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) (⟨465068339,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7038_valid endpointValue7039_valid endpointPass7038_10
theorem atomReplay7038 : Numerics.SpanFeatureBounds (atomOwner ⟨7038,by decide⟩) (atomSpan ⟨7038,by decide⟩) (atomLeft ⟨7038,by decide⟩) (atomRight ⟨7038,by decide⟩) := by
  have hs : atomSpan ⟨7038,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7038,by decide⟩ = (⟨1102368047,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7038,by decide⟩ = (⟨465068339,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7038_0_0j0
  · exact n7038_0_0j1
  · exact n7038_0_0j2
  · exact n7038_0_0j3
  · exact n7038_0_0j4
  · exact n7038_0_0j5
  · exact n7038_0_0j6
  · exact n7038_0_0j7
  · exact n7038_0_0j8
  · exact n7038_0_0j9
  · exact n7038_0_0j10
private theorem n7039_0_0j0 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t0
private theorem n7039_0_0j1 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t1
private theorem n7039_0_0j2 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t2
private theorem n7039_0_0j3 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t3
private theorem n7039_0_0j5 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t5
private theorem n7039_0_0j6 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7039_0_0v (fun _ => activeSpan131) n7039_0_0t6
private theorem n7039_0_0j7 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t7
private theorem n7039_0_0j8 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t8
private theorem n7039_0_0j9 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7039_0_0v (by simp) n7039_0_0t9
private theorem n7039_0_0j4 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7039_valid endpointValue7040_valid endpointPass7039_4
private theorem n7039_0_0j10 : SpanFeatureComponent (atomOwner ⟨7039,by decide⟩) 131 (⟨465068339,707788800,by decide,by decide⟩ : ℚ) (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7039_valid endpointValue7040_valid endpointPass7039_10
theorem atomReplay7039 : Numerics.SpanFeatureBounds (atomOwner ⟨7039,by decide⟩) (atomSpan ⟨7039,by decide⟩) (atomLeft ⟨7039,by decide⟩) (atomRight ⟨7039,by decide⟩) := by
  have hs : atomSpan ⟨7039,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7039,by decide⟩ = (⟨465068339,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7039,by decide⟩ = (⟨29764810387,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7039_0_0j0
  · exact n7039_0_0j1
  · exact n7039_0_0j2
  · exact n7039_0_0j3
  · exact n7039_0_0j4
  · exact n7039_0_0j5
  · exact n7039_0_0j6
  · exact n7039_0_0j7
  · exact n7039_0_0j8
  · exact n7039_0_0j9
  · exact n7039_0_0j10

theorem replayPart219 : CoversIndices AtomReplayed 7008 7040 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7008 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7008
  · intro h
    exact atomReplay7009
  · intro h
    exact atomReplay7010
  · intro h
    exact atomReplay7011
  · intro h
    exact atomReplay7012
  · intro h
    exact atomReplay7013
  · intro h
    exact atomReplay7014
  · intro h
    exact atomReplay7015
  · intro h
    exact atomReplay7016
  · intro h
    exact atomReplay7017
  · intro h
    exact atomReplay7018
  · intro h
    exact atomReplay7019
  · intro h
    exact atomReplay7020
  · intro h
    exact atomReplay7021
  · intro h
    exact atomReplay7022
  · intro h
    exact atomReplay7023
  · intro h
    exact atomReplay7024
  · intro h
    exact atomReplay7025
  · intro h
    exact atomReplay7026
  · intro h
    exact atomReplay7027
  · intro h
    exact atomReplay7028
  · intro h
    exact atomReplay7029
  · intro h
    exact atomReplay7030
  · intro h
    exact atomReplay7031
  · intro h
    exact atomReplay7032
  · intro h
    exact atomReplay7033
  · intro h
    exact atomReplay7034
  · intro h
    exact atomReplay7035
  · intro h
    exact atomReplay7036
  · intro h
    exact atomReplay7037
  · intro h
    exact atomReplay7038
  · intro h
    exact atomReplay7039
end Frankl.CertificateFeature
