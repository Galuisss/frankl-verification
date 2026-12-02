import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part228
import Frankl.CertificateFeatureReplay.Part226
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7296_0_0j0 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t0
private theorem n7296_0_0j1 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t1
private theorem n7296_0_0j2 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t2
private theorem n7296_0_0j3 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t3
private theorem n7296_0_0j5 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t5
private theorem n7296_0_0j6 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7296_0_0v (fun _ => activeSpan131) n7296_0_0t6
private theorem n7296_0_0j7 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t7
private theorem n7296_0_0j8 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t8
private theorem n7296_0_0j9 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7296_0_0v (by simp) n7296_0_0t9
private theorem n7296_0_0j4 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7296_valid endpointValue7297_valid endpointPass7296_4
private theorem n7296_0_0j10 : SpanFeatureComponent (atomOwner ⟨7296,by decide⟩) 131 (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7296_valid endpointValue7297_valid endpointPass7296_10
theorem atomReplay7296 : Numerics.SpanFeatureBounds (atomOwner ⟨7296,by decide⟩) (atomSpan ⟨7296,by decide⟩) (atomLeft ⟨7296,by decide⟩) (atomRight ⟨7296,by decide⟩) := by
  have hs : atomSpan ⟨7296,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7296,by decide⟩ = (⟨1106233833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7296,by decide⟩ = (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7296_0_0j0
  · exact n7296_0_0j1
  · exact n7296_0_0j2
  · exact n7296_0_0j3
  · exact n7296_0_0j4
  · exact n7296_0_0j5
  · exact n7296_0_0j6
  · exact n7296_0_0j7
  · exact n7296_0_0j8
  · exact n7296_0_0j9
  · exact n7296_0_0j10
private theorem n7297_0_0j0 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t0
private theorem n7297_0_0j1 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t1
private theorem n7297_0_0j2 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t2
private theorem n7297_0_0j3 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t3
private theorem n7297_0_0j5 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t5
private theorem n7297_0_0j6 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7297_0_0v (fun _ => activeSpan131) n7297_0_0t6
private theorem n7297_0_0j7 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t7
private theorem n7297_0_0j8 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t8
private theorem n7297_0_0j9 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7297_0_0v (by simp) n7297_0_0t9
private theorem n7297_0_0j4 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7297_valid endpointValue7298_valid endpointPass7297_4
private theorem n7297_0_0j10 : SpanFeatureComponent (atomOwner ⟨7297,by decide⟩) 131 (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7297_valid endpointValue7298_valid endpointPass7297_10
theorem atomReplay7297 : Numerics.SpanFeatureBounds (atomOwner ⟨7297,by decide⟩) (atomSpan ⟨7297,by decide⟩) (atomLeft ⟨7297,by decide⟩) (atomRight ⟨7297,by decide⟩) := by
  have hs : atomSpan ⟨7297,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7297,by decide⟩ = (⟨3733577389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7297,by decide⟩ = (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7297_0_0j0
  · exact n7297_0_0j1
  · exact n7297_0_0j2
  · exact n7297_0_0j3
  · exact n7297_0_0j4
  · exact n7297_0_0j5
  · exact n7297_0_0j6
  · exact n7297_0_0j7
  · exact n7297_0_0j8
  · exact n7297_0_0j9
  · exact n7297_0_0j10
private theorem n7298_0_0j0 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t0
private theorem n7298_0_0j1 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t1
private theorem n7298_0_0j2 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t2
private theorem n7298_0_0j3 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t3
private theorem n7298_0_0j5 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t5
private theorem n7298_0_0j6 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7298_0_0v (fun _ => activeSpan131) n7298_0_0t6
private theorem n7298_0_0j7 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t7
private theorem n7298_0_0j8 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t8
private theorem n7298_0_0j9 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7298_0_0v (by simp) n7298_0_0t9
private theorem n7298_0_0j4 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7298_valid endpointValue7299_valid endpointPass7298_4
private theorem n7298_0_0j10 : SpanFeatureComponent (atomOwner ⟨7298,by decide⟩) 131 (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) (⟨2160679,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7298_valid endpointValue7299_valid endpointPass7298_10
theorem atomReplay7298 : Numerics.SpanFeatureBounds (atomOwner ⟨7298,by decide⟩) (atomSpan ⟨7298,by decide⟩) (atomLeft ⟨7298,by decide⟩) (atomRight ⟨7298,by decide⟩) := by
  have hs : atomSpan ⟨7298,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7298,by decide⟩ = (⟨29868923449,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7298,by decide⟩ = (⟨2160679,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7298_0_0j0
  · exact n7298_0_0j1
  · exact n7298_0_0j2
  · exact n7298_0_0j3
  · exact n7298_0_0j4
  · exact n7298_0_0j5
  · exact n7298_0_0j6
  · exact n7298_0_0j7
  · exact n7298_0_0j8
  · exact n7298_0_0j9
  · exact n7298_0_0j10
private theorem n7299_0_0j0 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t0
private theorem n7299_0_0j1 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t1
private theorem n7299_0_0j2 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t2
private theorem n7299_0_0j3 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t3
private theorem n7299_0_0j5 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t5
private theorem n7299_0_0j6 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7299_0_0v (fun _ => activeSpan131) n7299_0_0t6
private theorem n7299_0_0j7 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t7
private theorem n7299_0_0j8 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t8
private theorem n7299_0_0j9 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7299_0_0v (by simp) n7299_0_0t9
private theorem n7299_0_0j4 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7299_valid endpointValue7300_valid endpointPass7299_4
private theorem n7299_0_0j10 : SpanFeatureComponent (atomOwner ⟨7299,by decide⟩) 131 (⟨2160679,3276800,by decide,by decide⟩ : ℚ) (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7299_valid endpointValue7300_valid endpointPass7299_10
theorem atomReplay7299 : Numerics.SpanFeatureBounds (atomOwner ⟨7299,by decide⟩) (atomSpan ⟨7299,by decide⟩) (atomLeft ⟨7299,by decide⟩) (atomRight ⟨7299,by decide⟩) := by
  have hs : atomSpan ⟨7299,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7299,by decide⟩ = (⟨2160679,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7299,by decide⟩ = (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7299_0_0j0
  · exact n7299_0_0j1
  · exact n7299_0_0j2
  · exact n7299_0_0j3
  · exact n7299_0_0j4
  · exact n7299_0_0j5
  · exact n7299_0_0j6
  · exact n7299_0_0j7
  · exact n7299_0_0j8
  · exact n7299_0_0j9
  · exact n7299_0_0j10
private theorem n7300_0_0j0 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t0
private theorem n7300_0_0j1 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t1
private theorem n7300_0_0j2 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t2
private theorem n7300_0_0j3 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t3
private theorem n7300_0_0j5 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t5
private theorem n7300_0_0j6 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7300_0_0v (fun _ => activeSpan131) n7300_0_0t6
private theorem n7300_0_0j7 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t7
private theorem n7300_0_0j8 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t8
private theorem n7300_0_0j9 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7300_0_0v (by simp) n7300_0_0t9
private theorem n7300_0_0j4 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7300_valid endpointValue7301_valid endpointPass7300_4
private theorem n7300_0_0j10 : SpanFeatureComponent (atomOwner ⟨7300,by decide⟩) 131 (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7300_valid endpointValue7301_valid endpointPass7300_10
theorem atomReplay7300 : Numerics.SpanFeatureBounds (atomOwner ⟨7300,by decide⟩) (atomSpan ⟨7300,by decide⟩) (atomLeft ⟨7300,by decide⟩) (atomRight ⟨7300,by decide⟩) := by
  have hs : atomSpan ⟨7300,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7300,by decide⟩ = (⟨29869528247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7300,by decide⟩ = (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7300_0_0j0
  · exact n7300_0_0j1
  · exact n7300_0_0j2
  · exact n7300_0_0j3
  · exact n7300_0_0j4
  · exact n7300_0_0j5
  · exact n7300_0_0j6
  · exact n7300_0_0j7
  · exact n7300_0_0j8
  · exact n7300_0_0j9
  · exact n7300_0_0j10
private theorem n7301_0_0j0 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t0
private theorem n7301_0_0j1 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t1
private theorem n7301_0_0j2 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t2
private theorem n7301_0_0j3 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t3
private theorem n7301_0_0j5 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t5
private theorem n7301_0_0j6 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7301_0_0v (fun _ => activeSpan131) n7301_0_0t6
private theorem n7301_0_0j7 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t7
private theorem n7301_0_0j8 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t8
private theorem n7301_0_0j9 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7301_0_0v (by simp) n7301_0_0t9
private theorem n7301_0_0j4 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7301_valid endpointValue7302_valid endpointPass7301_4
private theorem n7301_0_0j10 : SpanFeatureComponent (atomOwner ⟨7301,by decide⟩) 131 (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7301_valid endpointValue7302_valid endpointPass7301_10
theorem atomReplay7301 : Numerics.SpanFeatureBounds (atomOwner ⟨7301,by decide⟩) (atomSpan ⟨7301,by decide⟩) (atomLeft ⟨7301,by decide⟩) (atomRight ⟨7301,by decide⟩) := by
  have hs : atomSpan ⟨7301,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7301,by decide⟩ = (⟨3733728587,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7301,by decide⟩ = (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7301_0_0j0
  · exact n7301_0_0j1
  · exact n7301_0_0j2
  · exact n7301_0_0j3
  · exact n7301_0_0j4
  · exact n7301_0_0j5
  · exact n7301_0_0j6
  · exact n7301_0_0j7
  · exact n7301_0_0j8
  · exact n7301_0_0j9
  · exact n7301_0_0j10
private theorem n7302_0_0j0 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t0
private theorem n7302_0_0j1 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t1
private theorem n7302_0_0j2 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t2
private theorem n7302_0_0j3 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t3
private theorem n7302_0_0j5 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t5
private theorem n7302_0_0j6 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7302_0_0v (fun _ => activeSpan131) n7302_0_0t6
private theorem n7302_0_0j7 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t7
private theorem n7302_0_0j8 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t8
private theorem n7302_0_0j9 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7302_0_0v (by simp) n7302_0_0t9
private theorem n7302_0_0j4 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7302_valid endpointValue7303_valid endpointPass7302_4
private theorem n7302_0_0j10 : SpanFeatureComponent (atomOwner ⟨7302,by decide⟩) 131 (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) (⟨466725401,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7302_valid endpointValue7303_valid endpointPass7302_10
theorem atomReplay7302 : Numerics.SpanFeatureBounds (atomOwner ⟨7302,by decide⟩) (atomSpan ⟨7302,by decide⟩) (atomLeft ⟨7302,by decide⟩) (atomRight ⟨7302,by decide⟩) := by
  have hs : atomSpan ⟨7302,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7302,by decide⟩ = (⟨1106301031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7302,by decide⟩ = (⟨466725401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7302_0_0j0
  · exact n7302_0_0j1
  · exact n7302_0_0j2
  · exact n7302_0_0j3
  · exact n7302_0_0j4
  · exact n7302_0_0j5
  · exact n7302_0_0j6
  · exact n7302_0_0j7
  · exact n7302_0_0j8
  · exact n7302_0_0j9
  · exact n7302_0_0j10
private theorem n7303_0_0j0 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t0
private theorem n7303_0_0j1 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t1
private theorem n7303_0_0j2 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t2
private theorem n7303_0_0j3 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t3
private theorem n7303_0_0j5 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t5
private theorem n7303_0_0j6 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7303_0_0v (fun _ => activeSpan131) n7303_0_0t6
private theorem n7303_0_0j7 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t7
private theorem n7303_0_0j8 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t8
private theorem n7303_0_0j9 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7303_0_0v (by simp) n7303_0_0t9
private theorem n7303_0_0j4 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7303_valid endpointValue7304_valid endpointPass7303_4
private theorem n7303_0_0j10 : SpanFeatureComponent (atomOwner ⟨7303,by decide⟩) 131 (⟨466725401,707788800,by decide,by decide⟩ : ℚ) (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7303_valid endpointValue7304_valid endpointPass7303_10
theorem atomReplay7303 : Numerics.SpanFeatureBounds (atomOwner ⟨7303,by decide⟩) (atomSpan ⟨7303,by decide⟩) (atomLeft ⟨7303,by decide⟩) (atomRight ⟨7303,by decide⟩) := by
  have hs : atomSpan ⟨7303,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7303,by decide⟩ = (⟨466725401,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7303,by decide⟩ = (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7303_0_0j0
  · exact n7303_0_0j1
  · exact n7303_0_0j2
  · exact n7303_0_0j3
  · exact n7303_0_0j4
  · exact n7303_0_0j5
  · exact n7303_0_0j6
  · exact n7303_0_0j7
  · exact n7303_0_0j8
  · exact n7303_0_0j9
  · exact n7303_0_0j10
private theorem n7304_0_0j0 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t0
private theorem n7304_0_0j1 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t1
private theorem n7304_0_0j2 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t2
private theorem n7304_0_0j3 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t3
private theorem n7304_0_0j5 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t5
private theorem n7304_0_0j6 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7304_0_0v (fun _ => activeSpan131) n7304_0_0t6
private theorem n7304_0_0j7 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t7
private theorem n7304_0_0j8 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t8
private theorem n7304_0_0j9 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7304_0_0v (by simp) n7304_0_0t9
private theorem n7304_0_0j4 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7304_valid endpointValue7305_valid endpointPass7304_4
private theorem n7304_0_0j10 : SpanFeatureComponent (atomOwner ⟨7304,by decide⟩) 131 (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) (⟨138291747,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7304_valid endpointValue7305_valid endpointPass7304_10
theorem atomReplay7304 : Numerics.SpanFeatureBounds (atomOwner ⟨7304,by decide⟩) (atomSpan ⟨7304,by decide⟩) (atomLeft ⟨7304,by decide⟩) (atomRight ⟨7304,by decide⟩) := by
  have hs : atomSpan ⟨7304,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7304,by decide⟩ = (⟨29870722171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7304,by decide⟩ = (⟨138291747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7304_0_0j0
  · exact n7304_0_0j1
  · exact n7304_0_0j2
  · exact n7304_0_0j3
  · exact n7304_0_0j4
  · exact n7304_0_0j5
  · exact n7304_0_0j6
  · exact n7304_0_0j7
  · exact n7304_0_0j8
  · exact n7304_0_0j9
  · exact n7304_0_0j10
private theorem n7305_0_0j0 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t0
private theorem n7305_0_0j1 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t1
private theorem n7305_0_0j2 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t2
private theorem n7305_0_0j3 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t3
private theorem n7305_0_0j5 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t5
private theorem n7305_0_0j6 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7305_0_0v (fun _ => activeSpan131) n7305_0_0t6
private theorem n7305_0_0j7 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t7
private theorem n7305_0_0j8 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t8
private theorem n7305_0_0j9 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7305_0_0v (by simp) n7305_0_0t9
private theorem n7305_0_0j4 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7305_valid endpointValue7306_valid endpointPass7305_4
private theorem n7305_0_0j10 : SpanFeatureComponent (atomOwner ⟨7305,by decide⟩) 131 (⟨138291747,209715200,by decide,by decide⟩ : ℚ) (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7305_valid endpointValue7306_valid endpointPass7305_10
theorem atomReplay7305 : Numerics.SpanFeatureBounds (atomOwner ⟨7305,by decide⟩) (atomSpan ⟨7305,by decide⟩) (atomLeft ⟨7305,by decide⟩) (atomRight ⟨7305,by decide⟩) := by
  have hs : atomSpan ⟨7305,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7305,by decide⟩ = (⟨138291747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7305,by decide⟩ = (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7305_0_0j0
  · exact n7305_0_0j1
  · exact n7305_0_0j2
  · exact n7305_0_0j3
  · exact n7305_0_0j4
  · exact n7305_0_0j5
  · exact n7305_0_0j6
  · exact n7305_0_0j7
  · exact n7305_0_0j8
  · exact n7305_0_0j9
  · exact n7305_0_0j10
private theorem n7306_0_0j0 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t0
private theorem n7306_0_0j1 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t1
private theorem n7306_0_0j2 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t2
private theorem n7306_0_0j3 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t3
private theorem n7306_0_0j5 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t5
private theorem n7306_0_0j6 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7306_0_0v (fun _ => activeSpan131) n7306_0_0t6
private theorem n7306_0_0j7 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t7
private theorem n7306_0_0j8 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t8
private theorem n7306_0_0j9 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7306_0_0v (by simp) n7306_0_0t9
private theorem n7306_0_0j4 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7306_valid endpointValue7307_valid endpointPass7306_4
private theorem n7306_0_0j10 : SpanFeatureComponent (atomOwner ⟨7306,by decide⟩) 131 (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) (⟨911609,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7306_valid endpointValue7307_valid endpointPass7306_10
theorem atomReplay7306 : Numerics.SpanFeatureBounds (atomOwner ⟨7306,by decide⟩) (atomSpan ⟨7306,by decide⟩) (atomLeft ⟨7306,by decide⟩) (atomRight ⟨7306,by decide⟩) := by
  have hs : atomSpan ⟨7306,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7306,by decide⟩ = (⟨29871311201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7306,by decide⟩ = (⟨911609,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7306_0_0j0
  · exact n7306_0_0j1
  · exact n7306_0_0j2
  · exact n7306_0_0j3
  · exact n7306_0_0j4
  · exact n7306_0_0j5
  · exact n7306_0_0j6
  · exact n7306_0_0j7
  · exact n7306_0_0j8
  · exact n7306_0_0j9
  · exact n7306_0_0j10
private theorem n7307_0_0j0 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t0
private theorem n7307_0_0j1 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t1
private theorem n7307_0_0j2 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t2
private theorem n7307_0_0j3 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t3
private theorem n7307_0_0j5 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t5
private theorem n7307_0_0j6 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7307_0_0v (fun _ => activeSpan131) n7307_0_0t6
private theorem n7307_0_0j7 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t7
private theorem n7307_0_0j8 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t8
private theorem n7307_0_0j9 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7307_0_0v (by simp) n7307_0_0t9
private theorem n7307_0_0j4 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7307_valid endpointValue7308_valid endpointPass7307_4
private theorem n7307_0_0j10 : SpanFeatureComponent (atomOwner ⟨7307,by decide⟩) 131 (⟨911609,1382400,by decide,by decide⟩ : ℚ) (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7307_valid endpointValue7308_valid endpointPass7307_10
theorem atomReplay7307 : Numerics.SpanFeatureBounds (atomOwner ⟨7307,by decide⟩) (atomSpan ⟨7307,by decide⟩) (atomLeft ⟨7307,by decide⟩) (atomRight ⟨7307,by decide⟩) := by
  have hs : atomSpan ⟨7307,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7307,by decide⟩ = (⟨911609,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7307,by decide⟩ = (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7307_0_0j0
  · exact n7307_0_0j1
  · exact n7307_0_0j2
  · exact n7307_0_0j3
  · exact n7307_0_0j4
  · exact n7307_0_0j5
  · exact n7307_0_0j6
  · exact n7307_0_0j7
  · exact n7307_0_0j8
  · exact n7307_0_0j9
  · exact n7307_0_0j10
private theorem n7308_0_0j0 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t0
private theorem n7308_0_0j1 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t1
private theorem n7308_0_0j2 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t2
private theorem n7308_0_0j3 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t3
private theorem n7308_0_0j5 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t5
private theorem n7308_0_0j6 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7308_0_0v (fun _ => activeSpan131) n7308_0_0t6
private theorem n7308_0_0j7 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t7
private theorem n7308_0_0j8 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t8
private theorem n7308_0_0j9 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7308_0_0v (by simp) n7308_0_0t9
private theorem n7308_0_0j4 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7308_valid endpointValue7309_valid endpointPass7308_4
private theorem n7308_0_0j10 : SpanFeatureComponent (atomOwner ⟨7308,by decide⟩) 131 (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7308_valid endpointValue7309_valid endpointPass7308_10
theorem atomReplay7308 : Numerics.SpanFeatureBounds (atomOwner ⟨7308,by decide⟩) (atomSpan ⟨7308,by decide⟩) (atomLeft ⟨7308,by decide⟩) (atomRight ⟨7308,by decide⟩) := by
  have hs : atomSpan ⟨7308,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7308,by decide⟩ = (⟨1106366477,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7308,by decide⟩ = (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7308_0_0j0
  · exact n7308_0_0j1
  · exact n7308_0_0j2
  · exact n7308_0_0j3
  · exact n7308_0_0j4
  · exact n7308_0_0j5
  · exact n7308_0_0j6
  · exact n7308_0_0j7
  · exact n7308_0_0j8
  · exact n7308_0_0j9
  · exact n7308_0_0j10
private theorem n7309_0_0j0 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t0
private theorem n7309_0_0j1 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t1
private theorem n7309_0_0j2 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t2
private theorem n7309_0_0j3 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t3
private theorem n7309_0_0j5 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t5
private theorem n7309_0_0j6 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7309_0_0v (fun _ => activeSpan131) n7309_0_0t6
private theorem n7309_0_0j7 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t7
private theorem n7309_0_0j8 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t8
private theorem n7309_0_0j9 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7309_0_0v (by simp) n7309_0_0t9
private theorem n7309_0_0j4 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7309_valid endpointValue7310_valid endpointPass7309_4
private theorem n7309_0_0j10 : SpanFeatureComponent (atomOwner ⟨7309,by decide⟩) 131 (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7309_valid endpointValue7310_valid endpointPass7309_10
theorem atomReplay7309 : Numerics.SpanFeatureBounds (atomOwner ⟨7309,by decide⟩) (atomSpan ⟨7309,by decide⟩) (atomLeft ⟨7309,by decide⟩) (atomRight ⟨7309,by decide⟩) := by
  have hs : atomSpan ⟨7309,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7309,by decide⟩ = (⟨3734023087,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7309,by decide⟩ = (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7309_0_0j0
  · exact n7309_0_0j1
  · exact n7309_0_0j2
  · exact n7309_0_0j3
  · exact n7309_0_0j4
  · exact n7309_0_0j5
  · exact n7309_0_0j6
  · exact n7309_0_0j7
  · exact n7309_0_0j8
  · exact n7309_0_0j9
  · exact n7309_0_0j10
private theorem n7310_0_0j0 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t0
private theorem n7310_0_0j1 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t1
private theorem n7310_0_0j2 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t2
private theorem n7310_0_0j3 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t3
private theorem n7310_0_0j5 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t5
private theorem n7310_0_0j6 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7310_0_0v (fun _ => activeSpan131) n7310_0_0t6
private theorem n7310_0_0j7 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t7
private theorem n7310_0_0j8 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t8
private theorem n7310_0_0j9 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7310_0_0v (by simp) n7310_0_0t9
private theorem n7310_0_0j4 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7310_valid endpointValue7311_valid endpointPass7310_4
private theorem n7310_0_0j10 : SpanFeatureComponent (atomOwner ⟨7310,by decide⟩) 131 (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) (⟨17287477,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7310_valid endpointValue7311_valid endpointPass7310_10
theorem atomReplay7310 : Numerics.SpanFeatureBounds (atomOwner ⟨7310,by decide⟩) (atomSpan ⟨7310,by decide⟩) (atomLeft ⟨7310,by decide⟩) (atomRight ⟨7310,by decide⟩) := by
  have hs : atomSpan ⟨7310,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7310,by decide⟩ = (⟨29872473157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7310,by decide⟩ = (⟨17287477,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7310_0_0j0
  · exact n7310_0_0j1
  · exact n7310_0_0j2
  · exact n7310_0_0j3
  · exact n7310_0_0j4
  · exact n7310_0_0j5
  · exact n7310_0_0j6
  · exact n7310_0_0j7
  · exact n7310_0_0j8
  · exact n7310_0_0j9
  · exact n7310_0_0j10
private theorem n7311_0_0j0 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t0
private theorem n7311_0_0j1 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t1
private theorem n7311_0_0j2 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t2
private theorem n7311_0_0j3 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t3
private theorem n7311_0_0j5 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t5
private theorem n7311_0_0j6 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7311_0_0v (fun _ => activeSpan131) n7311_0_0t6
private theorem n7311_0_0j7 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t7
private theorem n7311_0_0j8 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t8
private theorem n7311_0_0j9 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7311_0_0v (by simp) n7311_0_0t9
private theorem n7311_0_0j4 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7311_valid endpointValue7312_valid endpointPass7311_4
private theorem n7311_0_0j10 : SpanFeatureComponent (atomOwner ⟨7311,by decide⟩) 131 (⟨17287477,26214400,by decide,by decide⟩ : ℚ) (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7311_valid endpointValue7312_valid endpointPass7311_10
theorem atomReplay7311 : Numerics.SpanFeatureBounds (atomOwner ⟨7311,by decide⟩) (atomSpan ⟨7311,by decide⟩) (atomLeft ⟨7311,by decide⟩) (atomRight ⟨7311,by decide⟩) := by
  have hs : atomSpan ⟨7311,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7311,by decide⟩ = (⟨17287477,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7311,by decide⟩ = (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7311_0_0j0
  · exact n7311_0_0j1
  · exact n7311_0_0j2
  · exact n7311_0_0j3
  · exact n7311_0_0j4
  · exact n7311_0_0j5
  · exact n7311_0_0j6
  · exact n7311_0_0j7
  · exact n7311_0_0j8
  · exact n7311_0_0j9
  · exact n7311_0_0j10
private theorem n7312_0_0j0 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t0
private theorem n7312_0_0j1 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t1
private theorem n7312_0_0j2 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t2
private theorem n7312_0_0j3 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t3
private theorem n7312_0_0j5 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t5
private theorem n7312_0_0j6 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7312_0_0v (fun _ => activeSpan131) n7312_0_0t6
private theorem n7312_0_0j7 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t7
private theorem n7312_0_0j8 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t8
private theorem n7312_0_0j9 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7312_0_0v (by simp) n7312_0_0t9
private theorem n7312_0_0j4 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7312_valid endpointValue7313_valid endpointPass7312_4
private theorem n7312_0_0j10 : SpanFeatureComponent (atomOwner ⟨7312,by decide⟩) 131 (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7312_valid endpointValue7313_valid endpointPass7312_10
theorem atomReplay7312 : Numerics.SpanFeatureBounds (atomOwner ⟨7312,by decide⟩) (atomSpan ⟨7312,by decide⟩) (atomLeft ⟨7312,by decide⟩) (atomRight ⟨7312,by decide⟩) := by
  have hs : atomSpan ⟨7312,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7312,by decide⟩ = (⟨29873045987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7312,by decide⟩ = (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7312_0_0j0
  · exact n7312_0_0j1
  · exact n7312_0_0j2
  · exact n7312_0_0j3
  · exact n7312_0_0j4
  · exact n7312_0_0j5
  · exact n7312_0_0j6
  · exact n7312_0_0j7
  · exact n7312_0_0j8
  · exact n7312_0_0j9
  · exact n7312_0_0j10
private theorem n7313_0_0j0 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t0
private theorem n7313_0_0j1 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t1
private theorem n7313_0_0j2 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t2
private theorem n7313_0_0j3 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t3
private theorem n7313_0_0j5 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t5
private theorem n7313_0_0j6 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7313_0_0v (fun _ => activeSpan131) n7313_0_0t6
private theorem n7313_0_0j7 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t7
private theorem n7313_0_0j8 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t8
private theorem n7313_0_0j9 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7313_0_0v (by simp) n7313_0_0t9
private theorem n7313_0_0j4 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7313_valid endpointValue7314_valid endpointPass7313_4
private theorem n7313_0_0j10 : SpanFeatureComponent (atomOwner ⟨7313,by decide⟩) 131 (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7313_valid endpointValue7314_valid endpointPass7313_10
theorem atomReplay7313 : Numerics.SpanFeatureBounds (atomOwner ⟨7313,by decide⟩) (atomSpan ⟨7313,by decide⟩) (atomLeft ⟨7313,by decide⟩) (atomRight ⟨7313,by decide⟩) := by
  have hs : atomSpan ⟨7313,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7313,by decide⟩ = (⟨3734166293,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7313,by decide⟩ = (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7313_0_0j0
  · exact n7313_0_0j1
  · exact n7313_0_0j2
  · exact n7313_0_0j3
  · exact n7313_0_0j4
  · exact n7313_0_0j5
  · exact n7313_0_0j6
  · exact n7313_0_0j7
  · exact n7313_0_0j8
  · exact n7313_0_0j9
  · exact n7313_0_0j10
private theorem n7314_0_0j0 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t0
private theorem n7314_0_0j1 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t1
private theorem n7314_0_0j2 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t2
private theorem n7314_0_0j3 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t3
private theorem n7314_0_0j5 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t5
private theorem n7314_0_0j6 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7314_0_0v (fun _ => activeSpan131) n7314_0_0t6
private theorem n7314_0_0j7 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t7
private theorem n7314_0_0j8 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t8
private theorem n7314_0_0j9 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7314_0_0v (by simp) n7314_0_0t9
private theorem n7314_0_0j4 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7314_valid endpointValue7315_valid endpointPass7314_4
private theorem n7314_0_0j10 : SpanFeatureComponent (atomOwner ⟨7314,by decide⟩) 131 (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) (⟨58347451,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7314_valid endpointValue7315_valid endpointPass7314_10
theorem atomReplay7314 : Numerics.SpanFeatureBounds (atomOwner ⟨7314,by decide⟩) (atomSpan ⟨7314,by decide⟩) (atomLeft ⟨7314,by decide⟩) (atomRight ⟨7314,by decide⟩) := by
  have hs : atomSpan ⟨7314,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7314,by decide⟩ = (⟨1106430123,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7314,by decide⟩ = (⟨58347451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7314_0_0j0
  · exact n7314_0_0j1
  · exact n7314_0_0j2
  · exact n7314_0_0j3
  · exact n7314_0_0j4
  · exact n7314_0_0j5
  · exact n7314_0_0j6
  · exact n7314_0_0j7
  · exact n7314_0_0j8
  · exact n7314_0_0j9
  · exact n7314_0_0j10
private theorem n7315_0_0j0 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t0
private theorem n7315_0_0j1 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t1
private theorem n7315_0_0j2 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t2
private theorem n7315_0_0j3 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t3
private theorem n7315_0_0j5 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t5
private theorem n7315_0_0j6 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7315_0_0v (fun _ => activeSpan131) n7315_0_0t6
private theorem n7315_0_0j7 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t7
private theorem n7315_0_0j8 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t8
private theorem n7315_0_0j9 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7315_0_0v (by simp) n7315_0_0t9
private theorem n7315_0_0j4 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7315_valid endpointValue7316_valid endpointPass7315_4
private theorem n7315_0_0j10 : SpanFeatureComponent (atomOwner ⟨7315,by decide⟩) 131 (⟨58347451,88473600,by decide,by decide⟩ : ℚ) (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7315_valid endpointValue7316_valid endpointPass7315_10
theorem atomReplay7315 : Numerics.SpanFeatureBounds (atomOwner ⟨7315,by decide⟩) (atomSpan ⟨7315,by decide⟩) (atomLeft ⟨7315,by decide⟩) (atomRight ⟨7315,by decide⟩) := by
  have hs : atomSpan ⟨7315,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7315,by decide⟩ = (⟨58347451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7315,by decide⟩ = (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7315_0_0j0
  · exact n7315_0_0j1
  · exact n7315_0_0j2
  · exact n7315_0_0j3
  · exact n7315_0_0j4
  · exact n7315_0_0j5
  · exact n7315_0_0j6
  · exact n7315_0_0j7
  · exact n7315_0_0j8
  · exact n7315_0_0j9
  · exact n7315_0_0j10
private theorem n7316_0_0j0 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t0
private theorem n7316_0_0j1 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t1
private theorem n7316_0_0j2 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t2
private theorem n7316_0_0j3 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t3
private theorem n7316_0_0j5 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t5
private theorem n7316_0_0j6 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7316_0_0v (fun _ => activeSpan131) n7316_0_0t6
private theorem n7316_0_0j7 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t7
private theorem n7316_0_0j8 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t8
private theorem n7316_0_0j9 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7316_0_0v (by simp) n7316_0_0t9
private theorem n7316_0_0j4 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7316_valid endpointValue7317_valid endpointPass7316_4
private theorem n7316_0_0j10 : SpanFeatureComponent (atomOwner ⟨7316,by decide⟩) 131 (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) (⟨138307657,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7316_valid endpointValue7317_valid endpointPass7316_10
theorem atomReplay7316 : Numerics.SpanFeatureBounds (atomOwner ⟨7316,by decide⟩) (atomSpan ⟨7316,by decide⟩) (atomLeft ⟨7316,by decide⟩) (atomRight ⟨7316,by decide⟩) := by
  have hs : atomSpan ⟨7316,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7316,by decide⟩ = (⟨29874175111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7316,by decide⟩ = (⟨138307657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7316_0_0j0
  · exact n7316_0_0j1
  · exact n7316_0_0j2
  · exact n7316_0_0j3
  · exact n7316_0_0j4
  · exact n7316_0_0j5
  · exact n7316_0_0j6
  · exact n7316_0_0j7
  · exact n7316_0_0j8
  · exact n7316_0_0j9
  · exact n7316_0_0j10
private theorem n7317_0_0j0 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t0
private theorem n7317_0_0j1 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t1
private theorem n7317_0_0j2 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t2
private theorem n7317_0_0j3 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t3
private theorem n7317_0_0j5 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t5
private theorem n7317_0_0j6 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7317_0_0v (fun _ => activeSpan131) n7317_0_0t6
private theorem n7317_0_0j7 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t7
private theorem n7317_0_0j8 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t8
private theorem n7317_0_0j9 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7317_0_0v (by simp) n7317_0_0t9
private theorem n7317_0_0j4 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7317_valid endpointValue7318_valid endpointPass7317_4
private theorem n7317_0_0j10 : SpanFeatureComponent (atomOwner ⟨7317,by decide⟩) 131 (⟨138307657,209715200,by decide,by decide⟩ : ℚ) (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7317_valid endpointValue7318_valid endpointPass7317_10
theorem atomReplay7317 : Numerics.SpanFeatureBounds (atomOwner ⟨7317,by decide⟩) (atomSpan ⟨7317,by decide⟩) (atomLeft ⟨7317,by decide⟩) (atomRight ⟨7317,by decide⟩) := by
  have hs : atomSpan ⟨7317,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7317,by decide⟩ = (⟨138307657,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7317,by decide⟩ = (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7317_0_0j0
  · exact n7317_0_0j1
  · exact n7317_0_0j2
  · exact n7317_0_0j3
  · exact n7317_0_0j4
  · exact n7317_0_0j5
  · exact n7317_0_0j6
  · exact n7317_0_0j7
  · exact n7317_0_0j8
  · exact n7317_0_0j9
  · exact n7317_0_0j10
private theorem n7318_0_0j0 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t0
private theorem n7318_0_0j1 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t1
private theorem n7318_0_0j2 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t2
private theorem n7318_0_0j3 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t3
private theorem n7318_0_0j5 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t5
private theorem n7318_0_0j6 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7318_0_0v (fun _ => activeSpan131) n7318_0_0t6
private theorem n7318_0_0j7 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t7
private theorem n7318_0_0j8 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t8
private theorem n7318_0_0j9 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7318_0_0v (by simp) n7318_0_0t9
private theorem n7318_0_0j4 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7318_valid endpointValue7319_valid endpointPass7318_4
private theorem n7318_0_0j10 : SpanFeatureComponent (atomOwner ⟨7318,by decide⟩) 131 (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) (⟨466796989,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7318_valid endpointValue7319_valid endpointPass7318_10
theorem atomReplay7318 : Numerics.SpanFeatureBounds (atomOwner ⟨7318,by decide⟩) (atomSpan ⟨7318,by decide⟩) (atomLeft ⟨7318,by decide⟩) (atomRight ⟨7318,by decide⟩) := by
  have hs : atomSpan ⟨7318,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7318,by decide⟩ = (⟨29874731309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7318,by decide⟩ = (⟨466796989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7318_0_0j0
  · exact n7318_0_0j1
  · exact n7318_0_0j2
  · exact n7318_0_0j3
  · exact n7318_0_0j4
  · exact n7318_0_0j5
  · exact n7318_0_0j6
  · exact n7318_0_0j7
  · exact n7318_0_0j8
  · exact n7318_0_0j9
  · exact n7318_0_0j10
private theorem n7319_0_0j0 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t0
private theorem n7319_0_0j1 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t1
private theorem n7319_0_0j2 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t2
private theorem n7319_0_0j3 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t3
private theorem n7319_0_0j5 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t5
private theorem n7319_0_0j6 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7319_0_0v (fun _ => activeSpan131) n7319_0_0t6
private theorem n7319_0_0j7 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t7
private theorem n7319_0_0j8 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t8
private theorem n7319_0_0j9 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7319_0_0v (by simp) n7319_0_0t9
private theorem n7319_0_0j4 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7319_valid endpointValue7320_valid endpointPass7319_4
private theorem n7319_0_0j10 : SpanFeatureComponent (atomOwner ⟨7319,by decide⟩) 131 (⟨466796989,707788800,by decide,by decide⟩ : ℚ) (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7319_valid endpointValue7320_valid endpointPass7319_10
theorem atomReplay7319 : Numerics.SpanFeatureBounds (atomOwner ⟨7319,by decide⟩) (atomSpan ⟨7319,by decide⟩) (atomLeft ⟨7319,by decide⟩) (atomRight ⟨7319,by decide⟩) := by
  have hs : atomSpan ⟨7319,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7319,by decide⟩ = (⟨466796989,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7319,by decide⟩ = (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7319_0_0j0
  · exact n7319_0_0j1
  · exact n7319_0_0j2
  · exact n7319_0_0j3
  · exact n7319_0_0j4
  · exact n7319_0_0j5
  · exact n7319_0_0j6
  · exact n7319_0_0j7
  · exact n7319_0_0j8
  · exact n7319_0_0j9
  · exact n7319_0_0j10
private theorem n7320_0_0j0 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t0
private theorem n7320_0_0j1 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t1
private theorem n7320_0_0j2 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t2
private theorem n7320_0_0j3 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t3
private theorem n7320_0_0j5 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t5
private theorem n7320_0_0j6 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7320_0_0v (fun _ => activeSpan131) n7320_0_0t6
private theorem n7320_0_0j7 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t7
private theorem n7320_0_0j8 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t8
private theorem n7320_0_0j9 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7320_0_0v (by simp) n7320_0_0t9
private theorem n7320_0_0j4 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7320_valid endpointValue7321_valid endpointPass7320_4
private theorem n7320_0_0j10 : SpanFeatureComponent (atomOwner ⟨7320,by decide⟩) 131 (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7320_valid endpointValue7321_valid endpointPass7320_10
theorem atomReplay7320 : Numerics.SpanFeatureBounds (atomOwner ⟨7320,by decide⟩) (atomSpan ⟨7320,by decide⟩) (atomLeft ⟨7320,by decide⟩) (atomRight ⟨7320,by decide⟩) := by
  have hs : atomSpan ⟨7320,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7320,by decide⟩ = (⟨1106491921,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7320,by decide⟩ = (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7320_0_0j0
  · exact n7320_0_0j1
  · exact n7320_0_0j2
  · exact n7320_0_0j3
  · exact n7320_0_0j4
  · exact n7320_0_0j5
  · exact n7320_0_0j6
  · exact n7320_0_0j7
  · exact n7320_0_0j8
  · exact n7320_0_0j9
  · exact n7320_0_0j10
private theorem n7321_0_0j0 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t0
private theorem n7321_0_0j1 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t1
private theorem n7321_0_0j2 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t2
private theorem n7321_0_0j3 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t3
private theorem n7321_0_0j5 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t5
private theorem n7321_0_0j6 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7321_0_0v (fun _ => activeSpan131) n7321_0_0t6
private theorem n7321_0_0j7 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t7
private theorem n7321_0_0j8 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t8
private theorem n7321_0_0j9 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7321_0_0v (by simp) n7321_0_0t9
private theorem n7321_0_0j4 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7321_valid endpointValue7322_valid endpointPass7321_4
private theorem n7321_0_0j10 : SpanFeatureComponent (atomOwner ⟨7321,by decide⟩) 131 (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7321_valid endpointValue7322_valid endpointPass7321_10
theorem atomReplay7321 : Numerics.SpanFeatureBounds (atomOwner ⟨7321,by decide⟩) (atomSpan ⟨7321,by decide⟩) (atomLeft ⟨7321,by decide⟩) (atomRight ⟨7321,by decide⟩) := by
  have hs : atomSpan ⟨7321,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7321,by decide⟩ = (⟨3734444377,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7321,by decide⟩ = (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7321_0_0j0
  · exact n7321_0_0j1
  · exact n7321_0_0j2
  · exact n7321_0_0j3
  · exact n7321_0_0j4
  · exact n7321_0_0j5
  · exact n7321_0_0j6
  · exact n7321_0_0j7
  · exact n7321_0_0j8
  · exact n7321_0_0j9
  · exact n7321_0_0j10
private theorem n7322_0_0j0 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t0
private theorem n7322_0_0j1 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t1
private theorem n7322_0_0j2 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t2
private theorem n7322_0_0j3 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t3
private theorem n7322_0_0j5 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t5
private theorem n7322_0_0j6 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7322_0_0v (fun _ => activeSpan131) n7322_0_0t6
private theorem n7322_0_0j7 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t7
private theorem n7322_0_0j8 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t8
private theorem n7322_0_0j9 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7322_0_0v (by simp) n7322_0_0t9
private theorem n7322_0_0j4 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7322_valid endpointValue7323_valid endpointPass7322_4
private theorem n7322_0_0j10 : SpanFeatureComponent (atomOwner ⟨7322,by decide⟩) 131 (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) (⟨270147,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7322_valid endpointValue7323_valid endpointPass7322_10
theorem atomReplay7322 : Numerics.SpanFeatureBounds (atomOwner ⟨7322,by decide⟩) (atomSpan ⟨7322,by decide⟩) (atomLeft ⟨7322,by decide⟩) (atomRight ⟨7322,by decide⟩) := by
  have hs : atomSpan ⟨7322,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7322,by decide⟩ = (⟨29875826737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7322,by decide⟩ = (⟨270147,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7322_0_0j0
  · exact n7322_0_0j1
  · exact n7322_0_0j2
  · exact n7322_0_0j3
  · exact n7322_0_0j4
  · exact n7322_0_0j5
  · exact n7322_0_0j6
  · exact n7322_0_0j7
  · exact n7322_0_0j8
  · exact n7322_0_0j9
  · exact n7322_0_0j10
private theorem n7323_0_0j0 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t0
private theorem n7323_0_0j1 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t1
private theorem n7323_0_0j2 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t2
private theorem n7323_0_0j3 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t3
private theorem n7323_0_0j5 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t5
private theorem n7323_0_0j6 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7323_0_0v (fun _ => activeSpan131) n7323_0_0t6
private theorem n7323_0_0j7 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t7
private theorem n7323_0_0j8 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t8
private theorem n7323_0_0j9 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7323_0_0v (by simp) n7323_0_0t9
private theorem n7323_0_0j4 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7323_valid endpointValue7324_valid endpointPass7323_4
private theorem n7323_0_0j10 : SpanFeatureComponent (atomOwner ⟨7323,by decide⟩) 131 (⟨270147,409600,by decide,by decide⟩ : ℚ) (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7323_valid endpointValue7324_valid endpointPass7323_10
theorem atomReplay7323 : Numerics.SpanFeatureBounds (atomOwner ⟨7323,by decide⟩) (atomSpan ⟨7323,by decide⟩) (atomLeft ⟨7323,by decide⟩) (atomRight ⟨7323,by decide⟩) := by
  have hs : atomSpan ⟨7323,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7323,by decide⟩ = (⟨270147,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7323,by decide⟩ = (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7323_0_0j0
  · exact n7323_0_0j1
  · exact n7323_0_0j2
  · exact n7323_0_0j3
  · exact n7323_0_0j4
  · exact n7323_0_0j5
  · exact n7323_0_0j6
  · exact n7323_0_0j7
  · exact n7323_0_0j8
  · exact n7323_0_0j9
  · exact n7323_0_0j10
private theorem n7324_0_0j0 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t0
private theorem n7324_0_0j1 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t1
private theorem n7324_0_0j2 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t2
private theorem n7324_0_0j3 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t3
private theorem n7324_0_0j5 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t5
private theorem n7324_0_0j6 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7324_0_0v (fun _ => activeSpan131) n7324_0_0t6
private theorem n7324_0_0j7 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t7
private theorem n7324_0_0j8 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t8
private theorem n7324_0_0j9 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7324_0_0v (by simp) n7324_0_0t9
private theorem n7324_0_0j4 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7324_valid endpointValue7325_valid endpointPass7324_4
private theorem n7324_0_0j10 : SpanFeatureComponent (atomOwner ⟨7324,by decide⟩) 131 (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7324_valid endpointValue7325_valid endpointPass7324_10
theorem atomReplay7324 : Numerics.SpanFeatureBounds (atomOwner ⟨7324,by decide⟩) (atomSpan ⟨7324,by decide⟩) (atomLeft ⟨7324,by decide⟩) (atomRight ⟨7324,by decide⟩) := by
  have hs : atomSpan ⟨7324,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7324,by decide⟩ = (⟨29876365871,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7324,by decide⟩ = (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7324_0_0j0
  · exact n7324_0_0j1
  · exact n7324_0_0j2
  · exact n7324_0_0j3
  · exact n7324_0_0j4
  · exact n7324_0_0j5
  · exact n7324_0_0j6
  · exact n7324_0_0j7
  · exact n7324_0_0j8
  · exact n7324_0_0j9
  · exact n7324_0_0j10
private theorem n7325_0_0j0 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t0
private theorem n7325_0_0j1 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t1
private theorem n7325_0_0j2 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t2
private theorem n7325_0_0j3 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t3
private theorem n7325_0_0j5 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t5
private theorem n7325_0_0j6 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7325_0_0v (fun _ => activeSpan131) n7325_0_0t6
private theorem n7325_0_0j7 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t7
private theorem n7325_0_0j8 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t8
private theorem n7325_0_0j9 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7325_0_0v (by simp) n7325_0_0t9
private theorem n7325_0_0j4 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7325_valid endpointValue7326_valid endpointPass7325_4
private theorem n7325_0_0j10 : SpanFeatureComponent (atomOwner ⟨7325,by decide⟩) 131 (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7325_valid endpointValue7326_valid endpointPass7325_10
theorem atomReplay7325 : Numerics.SpanFeatureBounds (atomOwner ⟨7325,by decide⟩) (atomSpan ⟨7325,by decide⟩) (atomLeft ⟨7325,by decide⟩) (atomRight ⟨7325,by decide⟩) := by
  have hs : atomSpan ⟨7325,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7325,by decide⟩ = (⟨3734579159,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7325,by decide⟩ = (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7325_0_0j0
  · exact n7325_0_0j1
  · exact n7325_0_0j2
  · exact n7325_0_0j3
  · exact n7325_0_0j4
  · exact n7325_0_0j5
  · exact n7325_0_0j6
  · exact n7325_0_0j7
  · exact n7325_0_0j8
  · exact n7325_0_0j9
  · exact n7325_0_0j10
private theorem n7326_0_0j0 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t0
private theorem n7326_0_0j1 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t1
private theorem n7326_0_0j2 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t2
private theorem n7326_0_0j3 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t3
private theorem n7326_0_0j5 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t5
private theorem n7326_0_0j6 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7326_0_0v (fun _ => activeSpan131) n7326_0_0t6
private theorem n7326_0_0j7 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t7
private theorem n7326_0_0j8 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t8
private theorem n7326_0_0j9 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7326_0_0v (by simp) n7326_0_0t9
private theorem n7326_0_0j4 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7326_valid endpointValue7327_valid endpointPass7326_4
private theorem n7326_0_0j10 : SpanFeatureComponent (atomOwner ⟨7326,by decide⟩) 131 (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) (⟨466830683,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7326_valid endpointValue7327_valid endpointPass7326_10
theorem atomReplay7326 : Numerics.SpanFeatureBounds (atomOwner ⟨7326,by decide⟩) (atomSpan ⟨7326,by decide⟩) (atomLeft ⟨7326,by decide⟩) (atomRight ⟨7326,by decide⟩) := by
  have hs : atomSpan ⟨7326,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7326,by decide⟩ = (⟨1106551823,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7326,by decide⟩ = (⟨466830683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7326_0_0j0
  · exact n7326_0_0j1
  · exact n7326_0_0j2
  · exact n7326_0_0j3
  · exact n7326_0_0j4
  · exact n7326_0_0j5
  · exact n7326_0_0j6
  · exact n7326_0_0j7
  · exact n7326_0_0j8
  · exact n7326_0_0j9
  · exact n7326_0_0j10
private theorem n7327_0_0j0 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t0
private theorem n7327_0_0j1 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t1
private theorem n7327_0_0j2 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t2
private theorem n7327_0_0j3 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t3
private theorem n7327_0_0j5 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t5
private theorem n7327_0_0j6 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes131) n7327_0_0v (fun _ => activeSpan131) n7327_0_0t6
private theorem n7327_0_0j7 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t7
private theorem n7327_0_0j8 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t8
private theorem n7327_0_0j9 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7327_0_0v (by simp) n7327_0_0t9
private theorem n7327_0_0j4 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion138.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7327_valid endpointValue7328_valid endpointPass7327_4
private theorem n7327_0_0j10 : SpanFeatureComponent (atomOwner ⟨7327,by decide⟩) 131 (⟨466830683,707788800,by decide,by decide⟩ : ℚ) (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion386.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7327_valid endpointValue7328_valid endpointPass7327_10
theorem atomReplay7327 : Numerics.SpanFeatureBounds (atomOwner ⟨7327,by decide⟩) (atomSpan ⟨7327,by decide⟩) (atomLeft ⟨7327,by decide⟩) (atomRight ⟨7327,by decide⟩) := by
  have hs : atomSpan ⟨7327,by decide⟩ = 131 := by decide +kernel
  have hl : atomLeft ⟨7327,by decide⟩ = (⟨466830683,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7327,by decide⟩ = (⟨29877426739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7327_0_0j0
  · exact n7327_0_0j1
  · exact n7327_0_0j2
  · exact n7327_0_0j3
  · exact n7327_0_0j4
  · exact n7327_0_0j5
  · exact n7327_0_0j6
  · exact n7327_0_0j7
  · exact n7327_0_0j8
  · exact n7327_0_0j9
  · exact n7327_0_0j10

theorem replayPart228 : CoversIndices AtomReplayed 7296 7328 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7296 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7296
  · intro h
    exact atomReplay7297
  · intro h
    exact atomReplay7298
  · intro h
    exact atomReplay7299
  · intro h
    exact atomReplay7300
  · intro h
    exact atomReplay7301
  · intro h
    exact atomReplay7302
  · intro h
    exact atomReplay7303
  · intro h
    exact atomReplay7304
  · intro h
    exact atomReplay7305
  · intro h
    exact atomReplay7306
  · intro h
    exact atomReplay7307
  · intro h
    exact atomReplay7308
  · intro h
    exact atomReplay7309
  · intro h
    exact atomReplay7310
  · intro h
    exact atomReplay7311
  · intro h
    exact atomReplay7312
  · intro h
    exact atomReplay7313
  · intro h
    exact atomReplay7314
  · intro h
    exact atomReplay7315
  · intro h
    exact atomReplay7316
  · intro h
    exact atomReplay7317
  · intro h
    exact atomReplay7318
  · intro h
    exact atomReplay7319
  · intro h
    exact atomReplay7320
  · intro h
    exact atomReplay7321
  · intro h
    exact atomReplay7322
  · intro h
    exact atomReplay7323
  · intro h
    exact atomReplay7324
  · intro h
    exact atomReplay7325
  · intro h
    exact atomReplay7326
  · intro h
    exact atomReplay7327
end Frankl.CertificateFeature
