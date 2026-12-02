import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part308
import Frankl.CertificateFeatureReplay.Part306
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9856_0_0j0 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t0
private theorem n9856_0_0j1 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t1
private theorem n9856_0_0j2 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t2
private theorem n9856_0_0j3 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t3
private theorem n9856_0_0j5 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t5
private theorem n9856_0_0j6 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9856_0_0v (fun _ => activeSpan136) n9856_0_0t6
private theorem n9856_0_0j7 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t7
private theorem n9856_0_0j8 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t8
private theorem n9856_0_0j9 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9856_0_0v (by simp) n9856_0_0t9
private theorem n9856_0_0j4 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9856_valid endpointValue9857_valid endpointPass9856_4
private theorem n9856_0_0j10 : SpanFeatureComponent (atomOwner ⟨9856,by decide⟩) 136 (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) (⟨17853589,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9856_valid endpointValue9857_valid endpointPass9856_10
theorem atomReplay9856 : Numerics.SpanFeatureBounds (atomOwner ⟨9856,by decide⟩) (atomSpan ⟨9856,by decide⟩) (atomLeft ⟨9856,by decide⟩) (atomRight ⟨9856,by decide⟩) := by
  have hs : atomSpan ⟨9856,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9856,by decide⟩ = (⟨30850632901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9856,by decide⟩ = (⟨17853589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9856_0_0j0
  · exact n9856_0_0j1
  · exact n9856_0_0j2
  · exact n9856_0_0j3
  · exact n9856_0_0j4
  · exact n9856_0_0j5
  · exact n9856_0_0j6
  · exact n9856_0_0j7
  · exact n9856_0_0j8
  · exact n9856_0_0j9
  · exact n9856_0_0j10
private theorem n9857_0_0j0 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t0
private theorem n9857_0_0j1 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t1
private theorem n9857_0_0j2 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t2
private theorem n9857_0_0j3 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t3
private theorem n9857_0_0j5 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t5
private theorem n9857_0_0j6 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9857_0_0v (fun _ => activeSpan136) n9857_0_0t6
private theorem n9857_0_0j7 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t7
private theorem n9857_0_0j8 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t8
private theorem n9857_0_0j9 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9857_0_0v (by simp) n9857_0_0t9
private theorem n9857_0_0j4 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9857_valid endpointValue9858_valid endpointPass9857_4
private theorem n9857_0_0j10 : SpanFeatureComponent (atomOwner ⟨9857,by decide⟩) 136 (⟨17853589,26214400,by decide,by decide⟩ : ℚ) (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9857_valid endpointValue9858_valid endpointPass9857_10
theorem atomReplay9857 : Numerics.SpanFeatureBounds (atomOwner ⟨9857,by decide⟩) (atomSpan ⟨9857,by decide⟩) (atomLeft ⟨9857,by decide⟩) (atomRight ⟨9857,by decide⟩) := by
  have hs : atomSpan ⟨9857,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9857,by decide⟩ = (⟨17853589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9857,by decide⟩ = (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9857_0_0j0
  · exact n9857_0_0j1
  · exact n9857_0_0j2
  · exact n9857_0_0j3
  · exact n9857_0_0j4
  · exact n9857_0_0j5
  · exact n9857_0_0j6
  · exact n9857_0_0j7
  · exact n9857_0_0j8
  · exact n9857_0_0j9
  · exact n9857_0_0j10
private theorem n9858_0_0j0 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t0
private theorem n9858_0_0j1 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t1
private theorem n9858_0_0j2 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t2
private theorem n9858_0_0j3 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t3
private theorem n9858_0_0j5 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t5
private theorem n9858_0_0j6 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9858_0_0v (fun _ => activeSpan136) n9858_0_0t6
private theorem n9858_0_0j7 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t7
private theorem n9858_0_0j8 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t8
private theorem n9858_0_0j9 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9858_0_0v (by simp) n9858_0_0t9
private theorem n9858_0_0j4 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9858_valid endpointValue9859_valid endpointPass9858_4
private theorem n9858_0_0j10 : SpanFeatureComponent (atomOwner ⟨9858,by decide⟩) 136 (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9858_valid endpointValue9859_valid endpointPass9858_10
theorem atomReplay9858 : Numerics.SpanFeatureBounds (atomOwner ⟨9858,by decide⟩) (atomSpan ⟨9858,by decide⟩) (atomLeft ⟨9858,by decide⟩) (atomRight ⟨9858,by decide⟩) := by
  have hs : atomSpan ⟨9858,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9858,by decide⟩ = (⟨30851371619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9858,by decide⟩ = (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9858_0_0j0
  · exact n9858_0_0j1
  · exact n9858_0_0j2
  · exact n9858_0_0j3
  · exact n9858_0_0j4
  · exact n9858_0_0j5
  · exact n9858_0_0j6
  · exact n9858_0_0j7
  · exact n9858_0_0j8
  · exact n9858_0_0j9
  · exact n9858_0_0j10
private theorem n9859_0_0j0 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t0
private theorem n9859_0_0j1 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t1
private theorem n9859_0_0j2 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t2
private theorem n9859_0_0j3 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t3
private theorem n9859_0_0j5 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t5
private theorem n9859_0_0j6 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9859_0_0v (fun _ => activeSpan136) n9859_0_0t6
private theorem n9859_0_0j7 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t7
private theorem n9859_0_0j8 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t8
private theorem n9859_0_0j9 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9859_0_0v (by simp) n9859_0_0t9
private theorem n9859_0_0j4 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9859_valid endpointValue9860_valid endpointPass9859_4
private theorem n9859_0_0j10 : SpanFeatureComponent (atomOwner ⟨9859,by decide⟩) 136 (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9859_valid endpointValue9860_valid endpointPass9859_10
theorem atomReplay9859 : Numerics.SpanFeatureBounds (atomOwner ⟨9859,by decide⟩) (atomSpan ⟨9859,by decide⟩) (atomLeft ⟨9859,by decide⟩) (atomRight ⟨9859,by decide⟩) := by
  have hs : atomSpan ⟨9859,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9859,by decide⟩ = (⟨3856467797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9859,by decide⟩ = (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9859_0_0j0
  · exact n9859_0_0j1
  · exact n9859_0_0j2
  · exact n9859_0_0j3
  · exact n9859_0_0j4
  · exact n9859_0_0j5
  · exact n9859_0_0j6
  · exact n9859_0_0j7
  · exact n9859_0_0j8
  · exact n9859_0_0j9
  · exact n9859_0_0j10
private theorem n9860_0_0j0 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t0
private theorem n9860_0_0j1 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t1
private theorem n9860_0_0j2 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t2
private theorem n9860_0_0j3 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t3
private theorem n9860_0_0j5 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t5
private theorem n9860_0_0j6 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9860_0_0v (fun _ => activeSpan136) n9860_0_0t6
private theorem n9860_0_0j7 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t7
private theorem n9860_0_0j8 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t8
private theorem n9860_0_0j9 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9860_0_0v (by simp) n9860_0_0t9
private theorem n9860_0_0j4 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9860_valid endpointValue9861_valid endpointPass9860_4
private theorem n9860_0_0j10 : SpanFeatureComponent (atomOwner ⟨9860,by decide⟩) 136 (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) (⟨60258763,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9860_valid endpointValue9861_valid endpointPass9860_10
theorem atomReplay9860 : Numerics.SpanFeatureBounds (atomOwner ⟨9860,by decide⟩) (atomSpan ⟨9860,by decide⟩) (atomLeft ⟨9860,by decide⟩) (atomRight ⟨9860,by decide⟩) := by
  have hs : atomSpan ⟨9860,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9860,by decide⟩ = (⟨1142670891,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9860,by decide⟩ = (⟨60258763,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9860_0_0j0
  · exact n9860_0_0j1
  · exact n9860_0_0j2
  · exact n9860_0_0j3
  · exact n9860_0_0j4
  · exact n9860_0_0j5
  · exact n9860_0_0j6
  · exact n9860_0_0j7
  · exact n9860_0_0j8
  · exact n9860_0_0j9
  · exact n9860_0_0j10
private theorem n9861_0_0j0 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t0
private theorem n9861_0_0j1 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t1
private theorem n9861_0_0j2 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t2
private theorem n9861_0_0j3 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t3
private theorem n9861_0_0j5 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t5
private theorem n9861_0_0j6 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9861_0_0v (fun _ => activeSpan136) n9861_0_0t6
private theorem n9861_0_0j7 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t7
private theorem n9861_0_0j8 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t8
private theorem n9861_0_0j9 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9861_0_0v (by simp) n9861_0_0t9
private theorem n9861_0_0j4 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9861_valid endpointValue9862_valid endpointPass9861_4
private theorem n9861_0_0j10 : SpanFeatureComponent (atomOwner ⟨9861,by decide⟩) 136 (⟨60258763,88473600,by decide,by decide⟩ : ℚ) (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9861_valid endpointValue9862_valid endpointPass9861_10
theorem atomReplay9861 : Numerics.SpanFeatureBounds (atomOwner ⟨9861,by decide⟩) (atomSpan ⟨9861,by decide⟩) (atomLeft ⟨9861,by decide⟩) (atomRight ⟨9861,by decide⟩) := by
  have hs : atomSpan ⟨9861,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9861,by decide⟩ = (⟨60258763,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9861,by decide⟩ = (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9861_0_0j0
  · exact n9861_0_0j1
  · exact n9861_0_0j2
  · exact n9861_0_0j3
  · exact n9861_0_0j4
  · exact n9861_0_0j5
  · exact n9861_0_0j6
  · exact n9861_0_0j7
  · exact n9861_0_0j8
  · exact n9861_0_0j9
  · exact n9861_0_0j10
private theorem n9862_0_0j0 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t0
private theorem n9862_0_0j1 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t1
private theorem n9862_0_0j2 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t2
private theorem n9862_0_0j3 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t3
private theorem n9862_0_0j5 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t5
private theorem n9862_0_0j6 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9862_0_0v (fun _ => activeSpan136) n9862_0_0t6
private theorem n9862_0_0j7 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t7
private theorem n9862_0_0j8 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t8
private theorem n9862_0_0j9 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9862_0_0v (by simp) n9862_0_0t9
private theorem n9862_0_0j4 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9862_valid endpointValue9863_valid endpointPass9862_4
private theorem n9862_0_0j10 : SpanFeatureComponent (atomOwner ⟨9862,by decide⟩) 136 (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) (⟨142839049,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9862_valid endpointValue9863_valid endpointPass9862_10
theorem atomReplay9862 : Numerics.SpanFeatureBounds (atomOwner ⟨9862,by decide⟩) (atomSpan ⟨9862,by decide⟩) (atomLeft ⟨9862,by decide⟩) (atomRight ⟨9862,by decide⟩) := by
  have hs : atomSpan ⟨9862,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9862,by decide⟩ = (⟨30852860167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9862,by decide⟩ = (⟨142839049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9862_0_0j0
  · exact n9862_0_0j1
  · exact n9862_0_0j2
  · exact n9862_0_0j3
  · exact n9862_0_0j4
  · exact n9862_0_0j5
  · exact n9862_0_0j6
  · exact n9862_0_0j7
  · exact n9862_0_0j8
  · exact n9862_0_0j9
  · exact n9862_0_0j10
private theorem n9863_0_0j0 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t0
private theorem n9863_0_0j1 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t1
private theorem n9863_0_0j2 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t2
private theorem n9863_0_0j3 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t3
private theorem n9863_0_0j5 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t5
private theorem n9863_0_0j6 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9863_0_0v (fun _ => activeSpan136) n9863_0_0t6
private theorem n9863_0_0j7 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t7
private theorem n9863_0_0j8 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t8
private theorem n9863_0_0j9 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9863_0_0v (by simp) n9863_0_0t9
private theorem n9863_0_0j4 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9863_valid endpointValue9864_valid endpointPass9863_4
private theorem n9863_0_0j10 : SpanFeatureComponent (atomOwner ⟨9863,by decide⟩) 136 (⟨142839049,209715200,by decide,by decide⟩ : ℚ) (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9863_valid endpointValue9864_valid endpointPass9863_10
theorem atomReplay9863 : Numerics.SpanFeatureBounds (atomOwner ⟨9863,by decide⟩) (atomSpan ⟨9863,by decide⟩) (atomLeft ⟨9863,by decide⟩) (atomRight ⟨9863,by decide⟩) := by
  have hs : atomSpan ⟨9863,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9863,by decide⟩ = (⟨142839049,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9863,by decide⟩ = (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9863_0_0j0
  · exact n9863_0_0j1
  · exact n9863_0_0j2
  · exact n9863_0_0j3
  · exact n9863_0_0j4
  · exact n9863_0_0j5
  · exact n9863_0_0j6
  · exact n9863_0_0j7
  · exact n9863_0_0j8
  · exact n9863_0_0j9
  · exact n9863_0_0j10
private theorem n9864_0_0j0 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t0
private theorem n9864_0_0j1 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t1
private theorem n9864_0_0j2 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t2
private theorem n9864_0_0j3 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t3
private theorem n9864_0_0j5 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t5
private theorem n9864_0_0j6 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9864_0_0v (fun _ => activeSpan136) n9864_0_0t6
private theorem n9864_0_0j7 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t7
private theorem n9864_0_0j8 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t8
private theorem n9864_0_0j9 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9864_0_0v (by simp) n9864_0_0t9
private theorem n9864_0_0j4 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9864_valid endpointValue9865_valid endpointPass9864_4
private theorem n9864_0_0j10 : SpanFeatureComponent (atomOwner ⟨9864,by decide⟩) 136 (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) (⟨482093533,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9864_valid endpointValue9865_valid endpointPass9864_10
theorem atomReplay9864 : Numerics.SpanFeatureBounds (atomOwner ⟨9864,by decide⟩) (atomSpan ⟨9864,by decide⟩) (atomLeft ⟨9864,by decide⟩) (atomRight ⟨9864,by decide⟩) := by
  have hs : atomSpan ⟨9864,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9864,by decide⟩ = (⟨30853609901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9864,by decide⟩ = (⟨482093533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9864_0_0j0
  · exact n9864_0_0j1
  · exact n9864_0_0j2
  · exact n9864_0_0j3
  · exact n9864_0_0j4
  · exact n9864_0_0j5
  · exact n9864_0_0j6
  · exact n9864_0_0j7
  · exact n9864_0_0j8
  · exact n9864_0_0j9
  · exact n9864_0_0j10
private theorem n9865_0_0j0 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t0
private theorem n9865_0_0j1 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t1
private theorem n9865_0_0j2 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t2
private theorem n9865_0_0j3 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t3
private theorem n9865_0_0j5 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t5
private theorem n9865_0_0j6 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9865_0_0v (fun _ => activeSpan136) n9865_0_0t6
private theorem n9865_0_0j7 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t7
private theorem n9865_0_0j8 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t8
private theorem n9865_0_0j9 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9865_0_0v (by simp) n9865_0_0t9
private theorem n9865_0_0j4 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9865_valid endpointValue9866_valid endpointPass9865_4
private theorem n9865_0_0j10 : SpanFeatureComponent (atomOwner ⟨9865,by decide⟩) 136 (⟨482093533,707788800,by decide,by decide⟩ : ℚ) (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9865_valid endpointValue9866_valid endpointPass9865_10
theorem atomReplay9865 : Numerics.SpanFeatureBounds (atomOwner ⟨9865,by decide⟩) (atomSpan ⟨9865,by decide⟩) (atomLeft ⟨9865,by decide⟩) (atomRight ⟨9865,by decide⟩) := by
  have hs : atomSpan ⟨9865,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9865,by decide⟩ = (⟨482093533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9865,by decide⟩ = (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9865_0_0j0
  · exact n9865_0_0j1
  · exact n9865_0_0j2
  · exact n9865_0_0j3
  · exact n9865_0_0j4
  · exact n9865_0_0j5
  · exact n9865_0_0j6
  · exact n9865_0_0j7
  · exact n9865_0_0j8
  · exact n9865_0_0j9
  · exact n9865_0_0j10
private theorem n9866_0_0j0 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t0
private theorem n9866_0_0j1 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t1
private theorem n9866_0_0j2 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t2
private theorem n9866_0_0j3 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t3
private theorem n9866_0_0j5 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t5
private theorem n9866_0_0j6 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9866_0_0v (fun _ => activeSpan136) n9866_0_0t6
private theorem n9866_0_0j7 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t7
private theorem n9866_0_0j8 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t8
private theorem n9866_0_0j9 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9866_0_0v (by simp) n9866_0_0t9
private theorem n9866_0_0j4 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9866_valid endpointValue9867_valid endpointPass9866_4
private theorem n9866_0_0j10 : SpanFeatureComponent (atomOwner ⟨9866,by decide⟩) 136 (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9866_valid endpointValue9867_valid endpointPass9866_10
theorem atomReplay9866 : Numerics.SpanFeatureBounds (atomOwner ⟨9866,by decide⟩) (atomSpan ⟨9866,by decide⟩) (atomLeft ⟨9866,by decide⟩) (atomRight ⟨9866,by decide⟩) := by
  have hs : atomSpan ⟨9866,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9866,by decide⟩ = (⟨1142754193,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9866,by decide⟩ = (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9866_0_0j0
  · exact n9866_0_0j1
  · exact n9866_0_0j2
  · exact n9866_0_0j3
  · exact n9866_0_0j4
  · exact n9866_0_0j5
  · exact n9866_0_0j6
  · exact n9866_0_0j7
  · exact n9866_0_0j8
  · exact n9866_0_0j9
  · exact n9866_0_0j10
private theorem n9867_0_0j0 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t0
private theorem n9867_0_0j1 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t1
private theorem n9867_0_0j2 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t2
private theorem n9867_0_0j3 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t3
private theorem n9867_0_0j5 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t5
private theorem n9867_0_0j6 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9867_0_0v (fun _ => activeSpan136) n9867_0_0t6
private theorem n9867_0_0j7 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t7
private theorem n9867_0_0j8 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t8
private theorem n9867_0_0j9 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9867_0_0v (by simp) n9867_0_0t9
private theorem n9867_0_0j4 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9867_valid endpointValue9868_valid endpointPass9867_4
private theorem n9867_0_0j10 : SpanFeatureComponent (atomOwner ⟨9867,by decide⟩) 136 (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9867_valid endpointValue9868_valid endpointPass9867_10
theorem atomReplay9867 : Numerics.SpanFeatureBounds (atomOwner ⟨9867,by decide⟩) (atomSpan ⟨9867,by decide⟩) (atomLeft ⟨9867,by decide⟩) (atomRight ⟨9867,by decide⟩) := by
  have hs : atomSpan ⟨9867,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9867,by decide⟩ = (⟨3856842649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9867,by decide⟩ = (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9867_0_0j0
  · exact n9867_0_0j1
  · exact n9867_0_0j2
  · exact n9867_0_0j3
  · exact n9867_0_0j4
  · exact n9867_0_0j5
  · exact n9867_0_0j6
  · exact n9867_0_0j7
  · exact n9867_0_0j8
  · exact n9867_0_0j9
  · exact n9867_0_0j10
private theorem n9868_0_0j0 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t0
private theorem n9868_0_0j1 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t1
private theorem n9868_0_0j2 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t2
private theorem n9868_0_0j3 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t3
private theorem n9868_0_0j5 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t5
private theorem n9868_0_0j6 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9868_0_0v (fun _ => activeSpan136) n9868_0_0t6
private theorem n9868_0_0j7 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t7
private theorem n9868_0_0j8 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t8
private theorem n9868_0_0j9 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9868_0_0v (by simp) n9868_0_0t9
private theorem n9868_0_0j4 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9868_valid endpointValue9869_valid endpointPass9868_4
private theorem n9868_0_0j10 : SpanFeatureComponent (atomOwner ⟨9868,by decide⟩) 136 (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) (⟨279003,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9868_valid endpointValue9869_valid endpointPass9868_10
theorem atomReplay9868 : Numerics.SpanFeatureBounds (atomOwner ⟨9868,by decide⟩) (atomSpan ⟨9868,by decide⟩) (atomLeft ⟨9868,by decide⟩) (atomRight ⟨9868,by decide⟩) := by
  have hs : atomSpan ⟨9868,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9868,by decide⟩ = (⟨30855120049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9868,by decide⟩ = (⟨279003,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9868_0_0j0
  · exact n9868_0_0j1
  · exact n9868_0_0j2
  · exact n9868_0_0j3
  · exact n9868_0_0j4
  · exact n9868_0_0j5
  · exact n9868_0_0j6
  · exact n9868_0_0j7
  · exact n9868_0_0j8
  · exact n9868_0_0j9
  · exact n9868_0_0j10
private theorem n9869_0_0j0 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t0
private theorem n9869_0_0j1 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t1
private theorem n9869_0_0j2 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t2
private theorem n9869_0_0j3 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t3
private theorem n9869_0_0j5 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t5
private theorem n9869_0_0j6 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9869_0_0v (fun _ => activeSpan136) n9869_0_0t6
private theorem n9869_0_0j7 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t7
private theorem n9869_0_0j8 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t8
private theorem n9869_0_0j9 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9869_0_0v (by simp) n9869_0_0t9
private theorem n9869_0_0j4 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9869_valid endpointValue9870_valid endpointPass9869_4
private theorem n9869_0_0j10 : SpanFeatureComponent (atomOwner ⟨9869,by decide⟩) 136 (⟨279003,409600,by decide,by decide⟩ : ℚ) (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9869_valid endpointValue9870_valid endpointPass9869_10
theorem atomReplay9869 : Numerics.SpanFeatureBounds (atomOwner ⟨9869,by decide⟩) (atomSpan ⟨9869,by decide⟩) (atomLeft ⟨9869,by decide⟩) (atomRight ⟨9869,by decide⟩) := by
  have hs : atomSpan ⟨9869,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9869,by decide⟩ = (⟨279003,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9869,by decide⟩ = (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9869_0_0j0
  · exact n9869_0_0j1
  · exact n9869_0_0j2
  · exact n9869_0_0j3
  · exact n9869_0_0j4
  · exact n9869_0_0j5
  · exact n9869_0_0j6
  · exact n9869_0_0j7
  · exact n9869_0_0j8
  · exact n9869_0_0j9
  · exact n9869_0_0j10
private theorem n9870_0_0j0 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t0
private theorem n9870_0_0j1 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t1
private theorem n9870_0_0j2 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t2
private theorem n9870_0_0j3 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t3
private theorem n9870_0_0j5 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t5
private theorem n9870_0_0j6 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9870_0_0v (fun _ => activeSpan136) n9870_0_0t6
private theorem n9870_0_0j7 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t7
private theorem n9870_0_0j8 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t8
private theorem n9870_0_0j9 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9870_0_0v (by simp) n9870_0_0t9
private theorem n9870_0_0j4 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9870_valid endpointValue9871_valid endpointPass9870_4
private theorem n9870_0_0j10 : SpanFeatureComponent (atomOwner ⟨9870,by decide⟩) 136 (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9870_valid endpointValue9871_valid endpointPass9870_10
theorem atomReplay9870 : Numerics.SpanFeatureBounds (atomOwner ⟨9870,by decide⟩) (atomSpan ⟨9870,by decide⟩) (atomLeft ⟨9870,by decide⟩) (atomRight ⟨9870,by decide⟩) := by
  have hs : atomSpan ⟨9870,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9870,by decide⟩ = (⟨30855880367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9870,by decide⟩ = (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9870_0_0j0
  · exact n9870_0_0j1
  · exact n9870_0_0j2
  · exact n9870_0_0j3
  · exact n9870_0_0j4
  · exact n9870_0_0j5
  · exact n9870_0_0j6
  · exact n9870_0_0j7
  · exact n9870_0_0j8
  · exact n9870_0_0j9
  · exact n9870_0_0j10
private theorem n9871_0_0j0 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t0
private theorem n9871_0_0j1 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t1
private theorem n9871_0_0j2 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t2
private theorem n9871_0_0j3 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t3
private theorem n9871_0_0j5 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t5
private theorem n9871_0_0j6 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9871_0_0v (fun _ => activeSpan136) n9871_0_0t6
private theorem n9871_0_0j7 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t7
private theorem n9871_0_0j8 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t8
private theorem n9871_0_0j9 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9871_0_0v (by simp) n9871_0_0t9
private theorem n9871_0_0j4 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9871_valid endpointValue9872_valid endpointPass9871_4
private theorem n9871_0_0j10 : SpanFeatureComponent (atomOwner ⟨9871,by decide⟩) 136 (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9871_valid endpointValue9872_valid endpointPass9871_10
theorem atomReplay9871 : Numerics.SpanFeatureBounds (atomOwner ⟨9871,by decide⟩) (atomSpan ⟨9871,by decide⟩) (atomLeft ⟨9871,by decide⟩) (atomRight ⟨9871,by decide⟩) := by
  have hs : atomSpan ⟨9871,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9871,by decide⟩ = (⟨3857032727,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9871,by decide⟩ = (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9871_0_0j0
  · exact n9871_0_0j1
  · exact n9871_0_0j2
  · exact n9871_0_0j3
  · exact n9871_0_0j4
  · exact n9871_0_0j5
  · exact n9871_0_0j6
  · exact n9871_0_0j7
  · exact n9871_0_0j8
  · exact n9871_0_0j9
  · exact n9871_0_0j10
private theorem n9872_0_0j0 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t0
private theorem n9872_0_0j1 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t1
private theorem n9872_0_0j2 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t2
private theorem n9872_0_0j3 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t3
private theorem n9872_0_0j5 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t5
private theorem n9872_0_0j6 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9872_0_0v (fun _ => activeSpan136) n9872_0_0t6
private theorem n9872_0_0j7 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t7
private theorem n9872_0_0j8 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t8
private theorem n9872_0_0j9 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9872_0_0v (by simp) n9872_0_0t9
private theorem n9872_0_0j4 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9872_valid endpointValue9873_valid endpointPass9872_4
private theorem n9872_0_0j10 : SpanFeatureComponent (atomOwner ⟨9872,by decide⟩) 136 (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) (⟨482141051,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9872_valid endpointValue9873_valid endpointPass9872_10
theorem atomReplay9872 : Numerics.SpanFeatureBounds (atomOwner ⟨9872,by decide⟩) (atomSpan ⟨9872,by decide⟩) (atomLeft ⟨9872,by decide⟩) (atomRight ⟨9872,by decide⟩) := by
  have hs : atomSpan ⟨9872,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9872,by decide⟩ = (⟨1142838671,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9872,by decide⟩ = (⟨482141051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9872_0_0j0
  · exact n9872_0_0j1
  · exact n9872_0_0j2
  · exact n9872_0_0j3
  · exact n9872_0_0j4
  · exact n9872_0_0j5
  · exact n9872_0_0j6
  · exact n9872_0_0j7
  · exact n9872_0_0j8
  · exact n9872_0_0j9
  · exact n9872_0_0j10
private theorem n9873_0_0j0 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t0
private theorem n9873_0_0j1 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t1
private theorem n9873_0_0j2 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t2
private theorem n9873_0_0j3 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t3
private theorem n9873_0_0j5 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t5
private theorem n9873_0_0j6 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9873_0_0v (fun _ => activeSpan136) n9873_0_0t6
private theorem n9873_0_0j7 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t7
private theorem n9873_0_0j8 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t8
private theorem n9873_0_0j9 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9873_0_0v (by simp) n9873_0_0t9
private theorem n9873_0_0j4 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9873_valid endpointValue9874_valid endpointPass9873_4
private theorem n9873_0_0j10 : SpanFeatureComponent (atomOwner ⟨9873,by decide⟩) 136 (⟨482141051,707788800,by decide,by decide⟩ : ℚ) (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9873_valid endpointValue9874_valid endpointPass9873_10
theorem atomReplay9873 : Numerics.SpanFeatureBounds (atomOwner ⟨9873,by decide⟩) (atomSpan ⟨9873,by decide⟩) (atomLeft ⟨9873,by decide⟩) (atomRight ⟨9873,by decide⟩) := by
  have hs : atomSpan ⟨9873,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9873,by decide⟩ = (⟨482141051,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9873,by decide⟩ = (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9873_0_0j0
  · exact n9873_0_0j1
  · exact n9873_0_0j2
  · exact n9873_0_0j3
  · exact n9873_0_0j4
  · exact n9873_0_0j5
  · exact n9873_0_0j6
  · exact n9873_0_0j7
  · exact n9873_0_0j8
  · exact n9873_0_0j9
  · exact n9873_0_0j10
private theorem n9874_0_0j0 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t0
private theorem n9874_0_0j1 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t1
private theorem n9874_0_0j2 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t2
private theorem n9874_0_0j3 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t3
private theorem n9874_0_0j5 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t5
private theorem n9874_0_0j6 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9874_0_0v (fun _ => activeSpan136) n9874_0_0t6
private theorem n9874_0_0j7 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t7
private theorem n9874_0_0j8 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t8
private theorem n9874_0_0j9 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9874_0_0v (by simp) n9874_0_0t9
private theorem n9874_0_0j4 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9874_valid endpointValue9875_valid endpointPass9874_4
private theorem n9874_0_0j10 : SpanFeatureComponent (atomOwner ⟨9874,by decide⟩) 136 (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) (⟨142860167,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9874_valid endpointValue9875_valid endpointPass9874_10
theorem atomReplay9874 : Numerics.SpanFeatureBounds (atomOwner ⟨9874,by decide⟩) (atomSpan ⟨9874,by decide⟩) (atomLeft ⟨9874,by decide⟩) (atomRight ⟨9874,by decide⟩) := by
  have hs : atomSpan ⟨9874,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9874,by decide⟩ = (⟨30857411251,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9874,by decide⟩ = (⟨142860167,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9874_0_0j0
  · exact n9874_0_0j1
  · exact n9874_0_0j2
  · exact n9874_0_0j3
  · exact n9874_0_0j4
  · exact n9874_0_0j5
  · exact n9874_0_0j6
  · exact n9874_0_0j7
  · exact n9874_0_0j8
  · exact n9874_0_0j9
  · exact n9874_0_0j10
private theorem n9875_0_0j0 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t0
private theorem n9875_0_0j1 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t1
private theorem n9875_0_0j2 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t2
private theorem n9875_0_0j3 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t3
private theorem n9875_0_0j5 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t5
private theorem n9875_0_0j6 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9875_0_0v (fun _ => activeSpan136) n9875_0_0t6
private theorem n9875_0_0j7 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t7
private theorem n9875_0_0j8 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t8
private theorem n9875_0_0j9 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9875_0_0v (by simp) n9875_0_0t9
private theorem n9875_0_0j4 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9875_valid endpointValue9876_valid endpointPass9875_4
private theorem n9875_0_0j10 : SpanFeatureComponent (atomOwner ⟨9875,by decide⟩) 136 (⟨142860167,209715200,by decide,by decide⟩ : ℚ) (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9875_valid endpointValue9876_valid endpointPass9875_10
theorem atomReplay9875 : Numerics.SpanFeatureBounds (atomOwner ⟨9875,by decide⟩) (atomSpan ⟨9875,by decide⟩) (atomLeft ⟨9875,by decide⟩) (atomRight ⟨9875,by decide⟩) := by
  have hs : atomSpan ⟨9875,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9875,by decide⟩ = (⟨142860167,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9875,by decide⟩ = (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9875_0_0j0
  · exact n9875_0_0j1
  · exact n9875_0_0j2
  · exact n9875_0_0j3
  · exact n9875_0_0j4
  · exact n9875_0_0j5
  · exact n9875_0_0j6
  · exact n9875_0_0j7
  · exact n9875_0_0j8
  · exact n9875_0_0j9
  · exact n9875_0_0j10
private theorem n9876_0_0j0 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t0
private theorem n9876_0_0j1 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t1
private theorem n9876_0_0j2 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t2
private theorem n9876_0_0j3 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t3
private theorem n9876_0_0j5 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t5
private theorem n9876_0_0j6 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9876_0_0v (fun _ => activeSpan136) n9876_0_0t6
private theorem n9876_0_0j7 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t7
private theorem n9876_0_0j8 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t8
private theorem n9876_0_0j9 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9876_0_0v (by simp) n9876_0_0t9
private theorem n9876_0_0j4 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9876_valid endpointValue9877_valid endpointPass9876_4
private theorem n9876_0_0j10 : SpanFeatureComponent (atomOwner ⟨9876,by decide⟩) 136 (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) (⟨60270641,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9876_valid endpointValue9877_valid endpointPass9876_10
theorem atomReplay9876 : Numerics.SpanFeatureBounds (atomOwner ⟨9876,by decide⟩) (atomSpan ⟨9876,by decide⟩) (atomLeft ⟨9876,by decide⟩) (atomRight ⟨9876,by decide⟩) := by
  have hs : atomSpan ⟨9876,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9876,by decide⟩ = (⟨30858181721,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9876,by decide⟩ = (⟨60270641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9876_0_0j0
  · exact n9876_0_0j1
  · exact n9876_0_0j2
  · exact n9876_0_0j3
  · exact n9876_0_0j4
  · exact n9876_0_0j5
  · exact n9876_0_0j6
  · exact n9876_0_0j7
  · exact n9876_0_0j8
  · exact n9876_0_0j9
  · exact n9876_0_0j10
private theorem n9877_0_0j0 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t0
private theorem n9877_0_0j1 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t1
private theorem n9877_0_0j2 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t2
private theorem n9877_0_0j3 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t3
private theorem n9877_0_0j5 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t5
private theorem n9877_0_0j6 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9877_0_0v (fun _ => activeSpan136) n9877_0_0t6
private theorem n9877_0_0j7 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t7
private theorem n9877_0_0j8 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t8
private theorem n9877_0_0j9 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9877_0_0v (by simp) n9877_0_0t9
private theorem n9877_0_0j4 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9877_valid endpointValue9878_valid endpointPass9877_4
private theorem n9877_0_0j10 : SpanFeatureComponent (atomOwner ⟨9877,by decide⟩) 136 (⟨60270641,88473600,by decide,by decide⟩ : ℚ) (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9877_valid endpointValue9878_valid endpointPass9877_10
theorem atomReplay9877 : Numerics.SpanFeatureBounds (atomOwner ⟨9877,by decide⟩) (atomSpan ⟨9877,by decide⟩) (atomLeft ⟨9877,by decide⟩) (atomRight ⟨9877,by decide⟩) := by
  have hs : atomSpan ⟨9877,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9877,by decide⟩ = (⟨60270641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9877,by decide⟩ = (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9877_0_0j0
  · exact n9877_0_0j1
  · exact n9877_0_0j2
  · exact n9877_0_0j3
  · exact n9877_0_0j4
  · exact n9877_0_0j5
  · exact n9877_0_0j6
  · exact n9877_0_0j7
  · exact n9877_0_0j8
  · exact n9877_0_0j9
  · exact n9877_0_0j10
private theorem n9878_0_0j0 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t0
private theorem n9878_0_0j1 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t1
private theorem n9878_0_0j2 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t2
private theorem n9878_0_0j3 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t3
private theorem n9878_0_0j5 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t5
private theorem n9878_0_0j6 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9878_0_0v (fun _ => activeSpan136) n9878_0_0t6
private theorem n9878_0_0j7 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t7
private theorem n9878_0_0j8 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t8
private theorem n9878_0_0j9 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9878_0_0v (by simp) n9878_0_0t9
private theorem n9878_0_0j4 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9878_valid endpointValue9879_valid endpointPass9878_4
private theorem n9878_0_0j10 : SpanFeatureComponent (atomOwner ⟨9878,by decide⟩) 136 (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9878_valid endpointValue9879_valid endpointPass9878_10
theorem atomReplay9878 : Numerics.SpanFeatureBounds (atomOwner ⟨9878,by decide⟩) (atomSpan ⟨9878,by decide⟩) (atomLeft ⟨9878,by decide⟩) (atomRight ⟨9878,by decide⟩) := by
  have hs : atomSpan ⟨9878,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9878,by decide⟩ = (⟨1142924277,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9878,by decide⟩ = (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9878_0_0j0
  · exact n9878_0_0j1
  · exact n9878_0_0j2
  · exact n9878_0_0j3
  · exact n9878_0_0j4
  · exact n9878_0_0j5
  · exact n9878_0_0j6
  · exact n9878_0_0j7
  · exact n9878_0_0j8
  · exact n9878_0_0j9
  · exact n9878_0_0j10
private theorem n9879_0_0j0 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t0
private theorem n9879_0_0j1 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t1
private theorem n9879_0_0j2 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t2
private theorem n9879_0_0j3 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t3
private theorem n9879_0_0j5 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t5
private theorem n9879_0_0j6 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9879_0_0v (fun _ => activeSpan136) n9879_0_0t6
private theorem n9879_0_0j7 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t7
private theorem n9879_0_0j8 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t8
private theorem n9879_0_0j9 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9879_0_0v (by simp) n9879_0_0t9
private theorem n9879_0_0j4 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9879_valid endpointValue9880_valid endpointPass9879_4
private theorem n9879_0_0j10 : SpanFeatureComponent (atomOwner ⟨9879,by decide⟩) 136 (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9879_valid endpointValue9880_valid endpointPass9879_10
theorem atomReplay9879 : Numerics.SpanFeatureBounds (atomOwner ⟨9879,by decide⟩) (atomSpan ⟨9879,by decide⟩) (atomLeft ⟨9879,by decide⟩) (atomRight ⟨9879,by decide⟩) := by
  have hs : atomSpan ⟨9879,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9879,by decide⟩ = (⟨3857417947,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9879,by decide⟩ = (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9879_0_0j0
  · exact n9879_0_0j1
  · exact n9879_0_0j2
  · exact n9879_0_0j3
  · exact n9879_0_0j4
  · exact n9879_0_0j5
  · exact n9879_0_0j6
  · exact n9879_0_0j7
  · exact n9879_0_0j8
  · exact n9879_0_0j9
  · exact n9879_0_0j10
private theorem n9880_0_0j0 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t0
private theorem n9880_0_0j1 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t1
private theorem n9880_0_0j2 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t2
private theorem n9880_0_0j3 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t3
private theorem n9880_0_0j5 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t5
private theorem n9880_0_0j6 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9880_0_0v (fun _ => activeSpan136) n9880_0_0t6
private theorem n9880_0_0j7 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t7
private theorem n9880_0_0j8 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t8
private theorem n9880_0_0j9 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9880_0_0v (by simp) n9880_0_0t9
private theorem n9880_0_0j4 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9880_valid endpointValue9881_valid endpointPass9880_4
private theorem n9880_0_0j10 : SpanFeatureComponent (atomOwner ⟨9880,by decide⟩) 136 (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) (⟨17858867,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9880_valid endpointValue9881_valid endpointPass9880_10
theorem atomReplay9880 : Numerics.SpanFeatureBounds (atomOwner ⟨9880,by decide⟩) (atomSpan ⟨9880,by decide⟩) (atomLeft ⟨9880,by decide⟩) (atomRight ⟨9880,by decide⟩) := by
  have hs : atomSpan ⟨9880,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9880,by decide⟩ = (⟨30859732477,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9880,by decide⟩ = (⟨17858867,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9880_0_0j0
  · exact n9880_0_0j1
  · exact n9880_0_0j2
  · exact n9880_0_0j3
  · exact n9880_0_0j4
  · exact n9880_0_0j5
  · exact n9880_0_0j6
  · exact n9880_0_0j7
  · exact n9880_0_0j8
  · exact n9880_0_0j9
  · exact n9880_0_0j10
private theorem n9881_0_0j0 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t0
private theorem n9881_0_0j1 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t1
private theorem n9881_0_0j2 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t2
private theorem n9881_0_0j3 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t3
private theorem n9881_0_0j5 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t5
private theorem n9881_0_0j6 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9881_0_0v (fun _ => activeSpan136) n9881_0_0t6
private theorem n9881_0_0j7 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t7
private theorem n9881_0_0j8 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t8
private theorem n9881_0_0j9 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9881_0_0v (by simp) n9881_0_0t9
private theorem n9881_0_0j4 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9881_valid endpointValue9882_valid endpointPass9881_4
private theorem n9881_0_0j10 : SpanFeatureComponent (atomOwner ⟨9881,by decide⟩) 136 (⟨17858867,26214400,by decide,by decide⟩ : ℚ) (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9881_valid endpointValue9882_valid endpointPass9881_10
theorem atomReplay9881 : Numerics.SpanFeatureBounds (atomOwner ⟨9881,by decide⟩) (atomSpan ⟨9881,by decide⟩) (atomLeft ⟨9881,by decide⟩) (atomRight ⟨9881,by decide⟩) := by
  have hs : atomSpan ⟨9881,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9881,by decide⟩ = (⟨17858867,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9881,by decide⟩ = (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9881_0_0j0
  · exact n9881_0_0j1
  · exact n9881_0_0j2
  · exact n9881_0_0j3
  · exact n9881_0_0j4
  · exact n9881_0_0j5
  · exact n9881_0_0j6
  · exact n9881_0_0j7
  · exact n9881_0_0j8
  · exact n9881_0_0j9
  · exact n9881_0_0j10
private theorem n9882_0_0j0 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t0
private theorem n9882_0_0j1 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t1
private theorem n9882_0_0j2 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t2
private theorem n9882_0_0j3 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t3
private theorem n9882_0_0j5 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t5
private theorem n9882_0_0j6 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9882_0_0v (fun _ => activeSpan136) n9882_0_0t6
private theorem n9882_0_0j7 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t7
private theorem n9882_0_0j8 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t8
private theorem n9882_0_0j9 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9882_0_0v (by simp) n9882_0_0t9
private theorem n9882_0_0j4 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9882_valid endpointValue9883_valid endpointPass9882_4
private theorem n9882_0_0j10 : SpanFeatureComponent (atomOwner ⟨9882,by decide⟩) 136 (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9882_valid endpointValue9883_valid endpointPass9882_10
theorem atomReplay9882 : Numerics.SpanFeatureBounds (atomOwner ⟨9882,by decide⟩) (atomSpan ⟨9882,by decide⟩) (atomLeft ⟨9882,by decide⟩) (atomRight ⟨9882,by decide⟩) := by
  have hs : atomSpan ⟨9882,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9882,by decide⟩ = (⟨30860512667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9882,by decide⟩ = (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9882_0_0j0
  · exact n9882_0_0j1
  · exact n9882_0_0j2
  · exact n9882_0_0j3
  · exact n9882_0_0j4
  · exact n9882_0_0j5
  · exact n9882_0_0j6
  · exact n9882_0_0j7
  · exact n9882_0_0j8
  · exact n9882_0_0j9
  · exact n9882_0_0j10
private theorem n9883_0_0j0 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t0
private theorem n9883_0_0j1 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t1
private theorem n9883_0_0j2 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t2
private theorem n9883_0_0j3 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t3
private theorem n9883_0_0j5 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t5
private theorem n9883_0_0j6 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9883_0_0v (fun _ => activeSpan136) n9883_0_0t6
private theorem n9883_0_0j7 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t7
private theorem n9883_0_0j8 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t8
private theorem n9883_0_0j9 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9883_0_0v (by simp) n9883_0_0t9
private theorem n9883_0_0j4 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9883_valid endpointValue9884_valid endpointPass9883_4
private theorem n9883_0_0j10 : SpanFeatureComponent (atomOwner ⟨9883,by decide⟩) 136 (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9883_valid endpointValue9884_valid endpointPass9883_10
theorem atomReplay9883 : Numerics.SpanFeatureBounds (atomOwner ⟨9883,by decide⟩) (atomSpan ⟨9883,by decide⟩) (atomLeft ⟨9883,by decide⟩) (atomRight ⟨9883,by decide⟩) := by
  have hs : atomSpan ⟨9883,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9883,by decide⟩ = (⟨3857612993,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9883,by decide⟩ = (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9883_0_0j0
  · exact n9883_0_0j1
  · exact n9883_0_0j2
  · exact n9883_0_0j3
  · exact n9883_0_0j4
  · exact n9883_0_0j5
  · exact n9883_0_0j6
  · exact n9883_0_0j7
  · exact n9883_0_0j8
  · exact n9883_0_0j9
  · exact n9883_0_0j10
private theorem n9884_0_0j0 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t0
private theorem n9884_0_0j1 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t1
private theorem n9884_0_0j2 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t2
private theorem n9884_0_0j3 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t3
private theorem n9884_0_0j5 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t5
private theorem n9884_0_0j6 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9884_0_0v (fun _ => activeSpan136) n9884_0_0t6
private theorem n9884_0_0j7 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t7
private theorem n9884_0_0j8 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t8
private theorem n9884_0_0j9 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9884_0_0v (by simp) n9884_0_0t9
private theorem n9884_0_0j4 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9884_valid endpointValue9885_valid endpointPass9884_4
private theorem n9884_0_0j10 : SpanFeatureComponent (atomOwner ⟨9884,by decide⟩) 136 (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) (⟨3679,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9884_valid endpointValue9885_valid endpointPass9884_10
theorem atomReplay9884 : Numerics.SpanFeatureBounds (atomOwner ⟨9884,by decide⟩) (atomSpan ⟨9884,by decide⟩) (atomLeft ⟨9884,by decide⟩) (atomRight ⟨9884,by decide⟩) := by
  have hs : atomSpan ⟨9884,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9884,by decide⟩ = (⟨1143010963,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9884,by decide⟩ = (⟨3679,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9884_0_0j0
  · exact n9884_0_0j1
  · exact n9884_0_0j2
  · exact n9884_0_0j3
  · exact n9884_0_0j4
  · exact n9884_0_0j5
  · exact n9884_0_0j6
  · exact n9884_0_0j7
  · exact n9884_0_0j8
  · exact n9884_0_0j9
  · exact n9884_0_0j10
private theorem n9885_0_0j0 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t0
private theorem n9885_0_0j1 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t1
private theorem n9885_0_0j2 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t2
private theorem n9885_0_0j3 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t3
private theorem n9885_0_0j5 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t5
private theorem n9885_0_0j6 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9885_0_0v (fun _ => activeSpan136) n9885_0_0t6
private theorem n9885_0_0j7 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t7
private theorem n9885_0_0j8 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t8
private theorem n9885_0_0j9 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9885_0_0v (by simp) n9885_0_0t9
private theorem n9885_0_0j4 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9885_valid endpointValue9886_valid endpointPass9885_4
private theorem n9885_0_0j10 : SpanFeatureComponent (atomOwner ⟨9885,by decide⟩) 136 (⟨3679,5400,by decide,by decide⟩ : ℚ) (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9885_valid endpointValue9886_valid endpointPass9885_10
theorem atomReplay9885 : Numerics.SpanFeatureBounds (atomOwner ⟨9885,by decide⟩) (atomSpan ⟨9885,by decide⟩) (atomLeft ⟨9885,by decide⟩) (atomRight ⟨9885,by decide⟩) := by
  have hs : atomSpan ⟨9885,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9885,by decide⟩ = (⟨3679,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9885,by decide⟩ = (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9885_0_0j0
  · exact n9885_0_0j1
  · exact n9885_0_0j2
  · exact n9885_0_0j3
  · exact n9885_0_0j4
  · exact n9885_0_0j5
  · exact n9885_0_0j6
  · exact n9885_0_0j7
  · exact n9885_0_0j8
  · exact n9885_0_0j9
  · exact n9885_0_0j10
private theorem n9886_0_0j0 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t0
private theorem n9886_0_0j1 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t1
private theorem n9886_0_0j2 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t2
private theorem n9886_0_0j3 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t3
private theorem n9886_0_0j5 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t5
private theorem n9886_0_0j6 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9886_0_0v (fun _ => activeSpan136) n9886_0_0t6
private theorem n9886_0_0j7 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t7
private theorem n9886_0_0j8 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t8
private theorem n9886_0_0j9 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9886_0_0v (by simp) n9886_0_0t9
private theorem n9886_0_0j4 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9886_valid endpointValue9887_valid endpointPass9886_4
private theorem n9886_0_0j10 : SpanFeatureComponent (atomOwner ⟨9886,by decide⟩) 136 (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) (⟨142881837,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9886_valid endpointValue9887_valid endpointPass9886_10
theorem atomReplay9886 : Numerics.SpanFeatureBounds (atomOwner ⟨9886,by decide⟩) (atomSpan ⟨9886,by decide⟩) (atomLeft ⟨9886,by decide⟩) (atomRight ⟨9886,by decide⟩) := by
  have hs : atomSpan ⟨9886,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9886,by decide⟩ = (⟨30862082431,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9886,by decide⟩ = (⟨142881837,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9886_0_0j0
  · exact n9886_0_0j1
  · exact n9886_0_0j2
  · exact n9886_0_0j3
  · exact n9886_0_0j4
  · exact n9886_0_0j5
  · exact n9886_0_0j6
  · exact n9886_0_0j7
  · exact n9886_0_0j8
  · exact n9886_0_0j9
  · exact n9886_0_0j10
private theorem n9887_0_0j0 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t0
private theorem n9887_0_0j1 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t1
private theorem n9887_0_0j2 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t2
private theorem n9887_0_0j3 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t3
private theorem n9887_0_0j5 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t5
private theorem n9887_0_0j6 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes136) n9887_0_0v (fun _ => activeSpan136) n9887_0_0t6
private theorem n9887_0_0j7 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t7
private theorem n9887_0_0j8 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t8
private theorem n9887_0_0j9 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9887_0_0v (by simp) n9887_0_0t9
private theorem n9887_0_0j4 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion143.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9887_valid endpointValue9888_valid endpointPass9887_4
private theorem n9887_0_0j10 : SpanFeatureComponent (atomOwner ⟨9887,by decide⟩) 136 (⟨142881837,209715200,by decide,by decide⟩ : ℚ) (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion391.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9887_valid endpointValue9888_valid endpointPass9887_10
theorem atomReplay9887 : Numerics.SpanFeatureBounds (atomOwner ⟨9887,by decide⟩) (atomSpan ⟨9887,by decide⟩) (atomLeft ⟨9887,by decide⟩) (atomRight ⟨9887,by decide⟩) := by
  have hs : atomSpan ⟨9887,by decide⟩ = 136 := by decide +kernel
  have hl : atomLeft ⟨9887,by decide⟩ = (⟨142881837,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9887,by decide⟩ = (⟨30862871909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9887_0_0j0
  · exact n9887_0_0j1
  · exact n9887_0_0j2
  · exact n9887_0_0j3
  · exact n9887_0_0j4
  · exact n9887_0_0j5
  · exact n9887_0_0j6
  · exact n9887_0_0j7
  · exact n9887_0_0j8
  · exact n9887_0_0j9
  · exact n9887_0_0j10

theorem replayPart308 : CoversIndices AtomReplayed 9856 9888 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9856 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9856
  · intro h
    exact atomReplay9857
  · intro h
    exact atomReplay9858
  · intro h
    exact atomReplay9859
  · intro h
    exact atomReplay9860
  · intro h
    exact atomReplay9861
  · intro h
    exact atomReplay9862
  · intro h
    exact atomReplay9863
  · intro h
    exact atomReplay9864
  · intro h
    exact atomReplay9865
  · intro h
    exact atomReplay9866
  · intro h
    exact atomReplay9867
  · intro h
    exact atomReplay9868
  · intro h
    exact atomReplay9869
  · intro h
    exact atomReplay9870
  · intro h
    exact atomReplay9871
  · intro h
    exact atomReplay9872
  · intro h
    exact atomReplay9873
  · intro h
    exact atomReplay9874
  · intro h
    exact atomReplay9875
  · intro h
    exact atomReplay9876
  · intro h
    exact atomReplay9877
  · intro h
    exact atomReplay9878
  · intro h
    exact atomReplay9879
  · intro h
    exact atomReplay9880
  · intro h
    exact atomReplay9881
  · intro h
    exact atomReplay9882
  · intro h
    exact atomReplay9883
  · intro h
    exact atomReplay9884
  · intro h
    exact atomReplay9885
  · intro h
    exact atomReplay9886
  · intro h
    exact atomReplay9887
end Frankl.CertificateFeature
