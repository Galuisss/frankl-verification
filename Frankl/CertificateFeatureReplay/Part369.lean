import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part369
import Frankl.CertificateFeatureReplay.Part367
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11808_0_0j0 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t0
private theorem n11808_0_0j1 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t1
private theorem n11808_0_0j2 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t2
private theorem n11808_0_0j3 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t3
private theorem n11808_0_0j5 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t5
private theorem n11808_0_0j6 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11808_0_0v (fun _ => activeSpan140) n11808_0_0t6
private theorem n11808_0_0j7 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t7
private theorem n11808_0_0j8 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t8
private theorem n11808_0_0j9 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11808_0_0v (by simp) n11808_0_0t9
private theorem n11808_0_0j4 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11808_valid endpointValue11809_valid endpointPass11808_4
private theorem n11808_0_0j10 : SpanFeatureComponent (atomOwner ⟨11808,by decide⟩) 140 (⟨29402567,41943040,by decide,by decide⟩ : ℚ) (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11808_valid endpointValue11809_valid endpointPass11808_10
theorem atomReplay11808 : Numerics.SpanFeatureBounds (atomOwner ⟨11808,by decide⟩) (atomSpan ⟨11808,by decide⟩) (atomLeft ⟨11808,by decide⟩) (atomRight ⟨11808,by decide⟩) := by
  have hs : atomSpan ⟨11808,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11808,by decide⟩ = (⟨29402567,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11808,by decide⟩ = (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11808_0_0j0
  · exact n11808_0_0j1
  · exact n11808_0_0j2
  · exact n11808_0_0j3
  · exact n11808_0_0j4
  · exact n11808_0_0j5
  · exact n11808_0_0j6
  · exact n11808_0_0j7
  · exact n11808_0_0j8
  · exact n11808_0_0j9
  · exact n11808_0_0j10
private theorem n11809_0_0j0 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t0
private theorem n11809_0_0j1 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t1
private theorem n11809_0_0j2 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t2
private theorem n11809_0_0j3 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t3
private theorem n11809_0_0j5 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t5
private theorem n11809_0_0j6 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11809_0_0v (fun _ => activeSpan140) n11809_0_0t6
private theorem n11809_0_0j7 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t7
private theorem n11809_0_0j8 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t8
private theorem n11809_0_0j9 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11809_0_0v (by simp) n11809_0_0t9
private theorem n11809_0_0j4 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11809_valid endpointValue11810_valid endpointPass11809_4
private theorem n11809_0_0j10 : SpanFeatureComponent (atomOwner ⟨11809,by decide⟩) 140 (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) (⟨969101,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11809_valid endpointValue11810_valid endpointPass11809_10
theorem atomReplay11809 : Numerics.SpanFeatureBounds (atomOwner ⟨11809,by decide⟩) (atomSpan ⟨11809,by decide⟩) (atomLeft ⟨11809,by decide⟩) (atomRight ⟨11809,by decide⟩) := by
  have hs : atomSpan ⟨11809,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11809,by decide⟩ = (⟨31755136481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11809,by decide⟩ = (⟨969101,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11809_0_0j0
  · exact n11809_0_0j1
  · exact n11809_0_0j2
  · exact n11809_0_0j3
  · exact n11809_0_0j4
  · exact n11809_0_0j5
  · exact n11809_0_0j6
  · exact n11809_0_0j7
  · exact n11809_0_0j8
  · exact n11809_0_0j9
  · exact n11809_0_0j10
private theorem n11810_0_0j0 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t0
private theorem n11810_0_0j1 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t1
private theorem n11810_0_0j2 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t2
private theorem n11810_0_0j3 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t3
private theorem n11810_0_0j5 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t5
private theorem n11810_0_0j6 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11810_0_0v (fun _ => activeSpan140) n11810_0_0t6
private theorem n11810_0_0j7 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t7
private theorem n11810_0_0j8 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t8
private theorem n11810_0_0j9 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11810_0_0v (by simp) n11810_0_0t9
private theorem n11810_0_0j4 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11810_valid endpointValue11811_valid endpointPass11810_4
private theorem n11810_0_0j10 : SpanFeatureComponent (atomOwner ⟨11810,by decide⟩) 140 (⟨969101,1382400,by decide,by decide⟩ : ℚ) (⟨235228649,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11810_valid endpointValue11811_valid endpointPass11810_10
theorem atomReplay11810 : Numerics.SpanFeatureBounds (atomOwner ⟨11810,by decide⟩) (atomSpan ⟨11810,by decide⟩) (atomLeft ⟨11810,by decide⟩) (atomRight ⟨11810,by decide⟩) := by
  have hs : atomSpan ⟨11810,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11810,by decide⟩ = (⟨969101,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11810,by decide⟩ = (⟨235228649,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11810_0_0j0
  · exact n11810_0_0j1
  · exact n11810_0_0j2
  · exact n11810_0_0j3
  · exact n11810_0_0j4
  · exact n11810_0_0j5
  · exact n11810_0_0j6
  · exact n11810_0_0j7
  · exact n11810_0_0j8
  · exact n11810_0_0j9
  · exact n11810_0_0j10
private theorem n11811_0_0j0 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t0
private theorem n11811_0_0j1 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t1
private theorem n11811_0_0j2 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t2
private theorem n11811_0_0j3 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t3
private theorem n11811_0_0j5 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t5
private theorem n11811_0_0j6 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11811_0_0v (fun _ => activeSpan140) n11811_0_0t6
private theorem n11811_0_0j7 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t7
private theorem n11811_0_0j8 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t8
private theorem n11811_0_0j9 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11811_0_0v (by simp) n11811_0_0t9
private theorem n11811_0_0j4 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11811_valid endpointValue11812_valid endpointPass11811_4
private theorem n11811_0_0j10 : SpanFeatureComponent (atomOwner ⟨11811,by decide⟩) 140 (⟨235228649,335544320,by decide,by decide⟩ : ℚ) (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11811_valid endpointValue11812_valid endpointPass11811_10
theorem atomReplay11811 : Numerics.SpanFeatureBounds (atomOwner ⟨11811,by decide⟩) (atomSpan ⟨11811,by decide⟩) (atomLeft ⟨11811,by decide⟩) (atomRight ⟨11811,by decide⟩) := by
  have hs : atomSpan ⟨11811,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11811,by decide⟩ = (⟨235228649,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11811,by decide⟩ = (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11811_0_0j0
  · exact n11811_0_0j1
  · exact n11811_0_0j2
  · exact n11811_0_0j3
  · exact n11811_0_0j4
  · exact n11811_0_0j5
  · exact n11811_0_0j6
  · exact n11811_0_0j7
  · exact n11811_0_0j8
  · exact n11811_0_0j9
  · exact n11811_0_0j10
private theorem n11812_0_0j0 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t0
private theorem n11812_0_0j1 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t1
private theorem n11812_0_0j2 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t2
private theorem n11812_0_0j3 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t3
private theorem n11812_0_0j5 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t5
private theorem n11812_0_0j6 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11812_0_0v (fun _ => activeSpan140) n11812_0_0t6
private theorem n11812_0_0j7 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t7
private theorem n11812_0_0j8 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t8
private theorem n11812_0_0j9 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11812_0_0v (by simp) n11812_0_0t9
private theorem n11812_0_0j4 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11812_valid endpointValue11813_valid endpointPass11812_4
private theorem n11812_0_0j10 : SpanFeatureComponent (atomOwner ⟨11812,by decide⟩) 140 (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11812_valid endpointValue11813_valid endpointPass11812_10
theorem atomReplay11812 : Numerics.SpanFeatureBounds (atomOwner ⟨11812,by decide⟩) (atomSpan ⟨11812,by decide⟩) (atomLeft ⟨11812,by decide⟩) (atomRight ⟨11812,by decide⟩) := by
  have hs : atomSpan ⟨11812,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11812,by decide⟩ = (⟨3969529327,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11812,by decide⟩ = (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11812_0_0j0
  · exact n11812_0_0j1
  · exact n11812_0_0j2
  · exact n11812_0_0j3
  · exact n11812_0_0j4
  · exact n11812_0_0j5
  · exact n11812_0_0j6
  · exact n11812_0_0j7
  · exact n11812_0_0j8
  · exact n11812_0_0j9
  · exact n11812_0_0j10
private theorem n11813_0_0j0 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t0
private theorem n11813_0_0j1 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t1
private theorem n11813_0_0j2 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t2
private theorem n11813_0_0j3 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t3
private theorem n11813_0_0j5 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t5
private theorem n11813_0_0j6 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11813_0_0v (fun _ => activeSpan140) n11813_0_0t6
private theorem n11813_0_0j7 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t7
private theorem n11813_0_0j8 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t8
private theorem n11813_0_0j9 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11813_0_0v (by simp) n11813_0_0t9
private theorem n11813_0_0j4 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11813_valid endpointValue11814_valid endpointPass11813_4
private theorem n11813_0_0j10 : SpanFeatureComponent (atomOwner ⟨11813,by decide⟩) 140 (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) (⟨18377877,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11813_valid endpointValue11814_valid endpointPass11813_10
theorem atomReplay11813 : Numerics.SpanFeatureBounds (atomOwner ⟨11813,by decide⟩) (atomSpan ⟨11813,by decide⟩) (atomLeft ⟨11813,by decide⟩) (atomRight ⟨11813,by decide⟩) := by
  have hs : atomSpan ⟨11813,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11813,by decide⟩ = (⟨6351320513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11813,by decide⟩ = (⟨18377877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11813_0_0j0
  · exact n11813_0_0j1
  · exact n11813_0_0j2
  · exact n11813_0_0j3
  · exact n11813_0_0j4
  · exact n11813_0_0j5
  · exact n11813_0_0j6
  · exact n11813_0_0j7
  · exact n11813_0_0j8
  · exact n11813_0_0j9
  · exact n11813_0_0j10
private theorem n11814_0_0j0 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t0
private theorem n11814_0_0j1 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t1
private theorem n11814_0_0j2 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t2
private theorem n11814_0_0j3 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t3
private theorem n11814_0_0j5 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t5
private theorem n11814_0_0j6 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11814_0_0v (fun _ => activeSpan140) n11814_0_0t6
private theorem n11814_0_0j7 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t7
private theorem n11814_0_0j8 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t8
private theorem n11814_0_0j9 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11814_0_0v (by simp) n11814_0_0t9
private theorem n11814_0_0j4 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11814_valid endpointValue11815_valid endpointPass11814_4
private theorem n11814_0_0j10 : SpanFeatureComponent (atomOwner ⟨11814,by decide⟩) 140 (⟨18377877,26214400,by decide,by decide⟩ : ℚ) (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11814_valid endpointValue11815_valid endpointPass11814_10
theorem atomReplay11814 : Numerics.SpanFeatureBounds (atomOwner ⟨11814,by decide⟩) (atomSpan ⟨11814,by decide⟩) (atomLeft ⟨11814,by decide⟩) (atomRight ⟨11814,by decide⟩) := by
  have hs : atomSpan ⟨11814,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11814,by decide⟩ = (⟨18377877,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11814,by decide⟩ = (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11814_0_0j0
  · exact n11814_0_0j1
  · exact n11814_0_0j2
  · exact n11814_0_0j3
  · exact n11814_0_0j4
  · exact n11814_0_0j5
  · exact n11814_0_0j6
  · exact n11814_0_0j7
  · exact n11814_0_0j8
  · exact n11814_0_0j9
  · exact n11814_0_0j10
private theorem n11815_0_0j0 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t0
private theorem n11815_0_0j1 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t1
private theorem n11815_0_0j2 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t2
private theorem n11815_0_0j3 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t3
private theorem n11815_0_0j5 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t5
private theorem n11815_0_0j6 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11815_0_0v (fun _ => activeSpan140) n11815_0_0t6
private theorem n11815_0_0j7 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t7
private theorem n11815_0_0j8 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t8
private theorem n11815_0_0j9 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11815_0_0v (by simp) n11815_0_0t9
private theorem n11815_0_0j4 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11815_valid endpointValue11816_valid endpointPass11815_4
private theorem n11815_0_0j10 : SpanFeatureComponent (atomOwner ⟨11815,by decide⟩) 140 (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11815_valid endpointValue11816_valid endpointPass11815_10
theorem atomReplay11815 : Numerics.SpanFeatureBounds (atomOwner ⟨11815,by decide⟩) (atomSpan ⟨11815,by decide⟩) (atomLeft ⟨11815,by decide⟩) (atomRight ⟨11815,by decide⟩) := by
  have hs : atomSpan ⟨11815,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11815,by decide⟩ = (⟨31757341283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11815,by decide⟩ = (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11815_0_0j0
  · exact n11815_0_0j1
  · exact n11815_0_0j2
  · exact n11815_0_0j3
  · exact n11815_0_0j4
  · exact n11815_0_0j5
  · exact n11815_0_0j6
  · exact n11815_0_0j7
  · exact n11815_0_0j8
  · exact n11815_0_0j9
  · exact n11815_0_0j10
private theorem n11816_0_0j0 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t0
private theorem n11816_0_0j1 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t1
private theorem n11816_0_0j2 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t2
private theorem n11816_0_0j3 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t3
private theorem n11816_0_0j5 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t5
private theorem n11816_0_0j6 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11816_0_0v (fun _ => activeSpan140) n11816_0_0t6
private theorem n11816_0_0j7 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t7
private theorem n11816_0_0j8 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t8
private theorem n11816_0_0j9 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11816_0_0v (by simp) n11816_0_0t9
private theorem n11816_0_0j4 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11816_valid endpointValue11817_valid endpointPass11816_4
private theorem n11816_0_0j10 : SpanFeatureComponent (atomOwner ⟨11816,by decide⟩) 140 (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11816_valid endpointValue11817_valid endpointPass11816_10
theorem atomReplay11816 : Numerics.SpanFeatureBounds (atomOwner ⟨11816,by decide⟩) (atomSpan ⟨11816,by decide⟩) (atomLeft ⟨11816,by decide⟩) (atomRight ⟨11816,by decide⟩) := by
  have hs : atomSpan ⟨11816,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11816,by decide⟩ = (⟨793942801,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11816,by decide⟩ = (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11816_0_0j0
  · exact n11816_0_0j1
  · exact n11816_0_0j2
  · exact n11816_0_0j3
  · exact n11816_0_0j4
  · exact n11816_0_0j5
  · exact n11816_0_0j6
  · exact n11816_0_0j7
  · exact n11816_0_0j8
  · exact n11816_0_0j9
  · exact n11816_0_0j10
private theorem n11817_0_0j0 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t0
private theorem n11817_0_0j1 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t1
private theorem n11817_0_0j2 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t2
private theorem n11817_0_0j3 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t3
private theorem n11817_0_0j5 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t5
private theorem n11817_0_0j6 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11817_0_0v (fun _ => activeSpan140) n11817_0_0t6
private theorem n11817_0_0j7 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t7
private theorem n11817_0_0j8 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t8
private theorem n11817_0_0j9 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11817_0_0v (by simp) n11817_0_0t9
private theorem n11817_0_0j4 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11817_valid endpointValue11818_valid endpointPass11817_4
private theorem n11817_0_0j10 : SpanFeatureComponent (atomOwner ⟨11817,by decide⟩) 140 (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) (⟨12405647,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11817_valid endpointValue11818_valid endpointPass11817_10
theorem atomReplay11817 : Numerics.SpanFeatureBounds (atomOwner ⟨11817,by decide⟩) (atomSpan ⟨11817,by decide⟩) (atomLeft ⟨11817,by decide⟩) (atomRight ⟨11817,by decide⟩) := by
  have hs : atomSpan ⟨11817,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11817,by decide⟩ = (⟨1176225323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11817,by decide⟩ = (⟨12405647,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11817_0_0j0
  · exact n11817_0_0j1
  · exact n11817_0_0j2
  · exact n11817_0_0j3
  · exact n11817_0_0j4
  · exact n11817_0_0j5
  · exact n11817_0_0j6
  · exact n11817_0_0j7
  · exact n11817_0_0j8
  · exact n11817_0_0j9
  · exact n11817_0_0j10
private theorem n11818_0_0j0 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t0
private theorem n11818_0_0j1 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t1
private theorem n11818_0_0j2 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t2
private theorem n11818_0_0j3 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t3
private theorem n11818_0_0j5 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t5
private theorem n11818_0_0j6 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11818_0_0v (fun _ => activeSpan140) n11818_0_0t6
private theorem n11818_0_0j7 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t7
private theorem n11818_0_0j8 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t8
private theorem n11818_0_0j9 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11818_0_0v (by simp) n11818_0_0t9
private theorem n11818_0_0j4 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11818_valid endpointValue11819_valid endpointPass11818_4
private theorem n11818_0_0j10 : SpanFeatureComponent (atomOwner ⟨11818,by decide⟩) 140 (⟨12405647,17694720,by decide,by decide⟩ : ℚ) (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11818_valid endpointValue11819_valid endpointPass11818_10
theorem atomReplay11818 : Numerics.SpanFeatureBounds (atomOwner ⟨11818,by decide⟩) (atomSpan ⟨11818,by decide⟩) (atomLeft ⟨11818,by decide⟩) (atomRight ⟨11818,by decide⟩) := by
  have hs : atomSpan ⟨11818,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11818,by decide⟩ = (⟨12405647,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11818,by decide⟩ = (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11818_0_0j0
  · exact n11818_0_0j1
  · exact n11818_0_0j2
  · exact n11818_0_0j3
  · exact n11818_0_0j4
  · exact n11818_0_0j5
  · exact n11818_0_0j6
  · exact n11818_0_0j7
  · exact n11818_0_0j8
  · exact n11818_0_0j9
  · exact n11818_0_0j10
private theorem n11819_0_0j0 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t0
private theorem n11819_0_0j1 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t1
private theorem n11819_0_0j2 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t2
private theorem n11819_0_0j3 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t3
private theorem n11819_0_0j5 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t5
private theorem n11819_0_0j6 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11819_0_0v (fun _ => activeSpan140) n11819_0_0t6
private theorem n11819_0_0j7 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t7
private theorem n11819_0_0j8 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t8
private theorem n11819_0_0j9 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11819_0_0v (by simp) n11819_0_0t9
private theorem n11819_0_0j4 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11819_valid endpointValue11820_valid endpointPass11819_4
private theorem n11819_0_0j10 : SpanFeatureComponent (atomOwner ⟨11819,by decide⟩) 140 (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) (⟨147033353,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11819_valid endpointValue11820_valid endpointPass11819_10
theorem atomReplay11819 : Numerics.SpanFeatureBounds (atomOwner ⟨11819,by decide⟩) (atomSpan ⟨11819,by decide⟩) (atomLeft ⟨11819,by decide⟩) (atomRight ⟨11819,by decide⟩) := by
  have hs : atomSpan ⟨11819,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11819,by decide⟩ = (⟨31758829831,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11819,by decide⟩ = (⟨147033353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11819_0_0j0
  · exact n11819_0_0j1
  · exact n11819_0_0j2
  · exact n11819_0_0j3
  · exact n11819_0_0j4
  · exact n11819_0_0j5
  · exact n11819_0_0j6
  · exact n11819_0_0j7
  · exact n11819_0_0j8
  · exact n11819_0_0j9
  · exact n11819_0_0j10
private theorem n11820_0_0j0 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t0
private theorem n11820_0_0j1 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t1
private theorem n11820_0_0j2 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t2
private theorem n11820_0_0j3 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t3
private theorem n11820_0_0j5 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t5
private theorem n11820_0_0j6 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11820_0_0v (fun _ => activeSpan140) n11820_0_0t6
private theorem n11820_0_0j7 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t7
private theorem n11820_0_0j8 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t8
private theorem n11820_0_0j9 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11820_0_0v (by simp) n11820_0_0t9
private theorem n11820_0_0j4 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11820_valid endpointValue11821_valid endpointPass11820_4
private theorem n11820_0_0j10 : SpanFeatureComponent (atomOwner ⟨11820,by decide⟩) 140 (⟨147033353,209715200,by decide,by decide⟩ : ℚ) (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11820_valid endpointValue11821_valid endpointPass11820_10
theorem atomReplay11820 : Numerics.SpanFeatureBounds (atomOwner ⟨11820,by decide⟩) (atomSpan ⟨11820,by decide⟩) (atomLeft ⟨11820,by decide⟩) (atomRight ⟨11820,by decide⟩) := by
  have hs : atomSpan ⟨11820,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11820,by decide⟩ = (⟨147033353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11820,by decide⟩ = (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11820_0_0j0
  · exact n11820_0_0j1
  · exact n11820_0_0j2
  · exact n11820_0_0j3
  · exact n11820_0_0j4
  · exact n11820_0_0j5
  · exact n11820_0_0j6
  · exact n11820_0_0j7
  · exact n11820_0_0j8
  · exact n11820_0_0j9
  · exact n11820_0_0j10
private theorem n11821_0_0j0 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t0
private theorem n11821_0_0j1 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t1
private theorem n11821_0_0j2 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t2
private theorem n11821_0_0j3 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t3
private theorem n11821_0_0j5 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t5
private theorem n11821_0_0j6 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11821_0_0v (fun _ => activeSpan140) n11821_0_0t6
private theorem n11821_0_0j7 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t7
private theorem n11821_0_0j8 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t8
private theorem n11821_0_0j9 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11821_0_0v (by simp) n11821_0_0t9
private theorem n11821_0_0j4 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11821_valid endpointValue11822_valid endpointPass11821_4
private theorem n11821_0_0j10 : SpanFeatureComponent (atomOwner ⟨11821,by decide⟩) 140 (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) (⟨496249309,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11821_valid endpointValue11822_valid endpointPass11821_10
theorem atomReplay11821 : Numerics.SpanFeatureBounds (atomOwner ⟨11821,by decide⟩) (atomSpan ⟨11821,by decide⟩) (atomLeft ⟨11821,by decide⟩) (atomRight ⟨11821,by decide⟩) := by
  have hs : atomSpan ⟨11821,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11821,by decide⟩ = (⟨6351915913,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11821,by decide⟩ = (⟨496249309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11821_0_0j0
  · exact n11821_0_0j1
  · exact n11821_0_0j2
  · exact n11821_0_0j3
  · exact n11821_0_0j4
  · exact n11821_0_0j5
  · exact n11821_0_0j6
  · exact n11821_0_0j7
  · exact n11821_0_0j8
  · exact n11821_0_0j9
  · exact n11821_0_0j10
private theorem n11822_0_0j0 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t0
private theorem n11822_0_0j1 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t1
private theorem n11822_0_0j2 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t2
private theorem n11822_0_0j3 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t3
private theorem n11822_0_0j5 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t5
private theorem n11822_0_0j6 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11822_0_0v (fun _ => activeSpan140) n11822_0_0t6
private theorem n11822_0_0j7 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t7
private theorem n11822_0_0j8 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t8
private theorem n11822_0_0j9 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11822_0_0v (by simp) n11822_0_0t9
private theorem n11822_0_0j4 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11822_valid endpointValue11823_valid endpointPass11822_4
private theorem n11822_0_0j10 : SpanFeatureComponent (atomOwner ⟨11822,by decide⟩) 140 (⟨496249309,707788800,by decide,by decide⟩ : ℚ) (⟨47052345,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11822_valid endpointValue11823_valid endpointPass11822_10
theorem atomReplay11822 : Numerics.SpanFeatureBounds (atomOwner ⟨11822,by decide⟩) (atomSpan ⟨11822,by decide⟩) (atomLeft ⟨11822,by decide⟩) (atomRight ⟨11822,by decide⟩) := by
  have hs : atomSpan ⟨11822,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11822,by decide⟩ = (⟨496249309,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11822,by decide⟩ = (⟨47052345,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11822_0_0j0
  · exact n11822_0_0j1
  · exact n11822_0_0j2
  · exact n11822_0_0j3
  · exact n11822_0_0j4
  · exact n11822_0_0j5
  · exact n11822_0_0j6
  · exact n11822_0_0j7
  · exact n11822_0_0j8
  · exact n11822_0_0j9
  · exact n11822_0_0j10
private theorem n11823_0_0j0 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t0
private theorem n11823_0_0j1 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t1
private theorem n11823_0_0j2 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t2
private theorem n11823_0_0j3 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t3
private theorem n11823_0_0j5 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t5
private theorem n11823_0_0j6 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11823_0_0v (fun _ => activeSpan140) n11823_0_0t6
private theorem n11823_0_0j7 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t7
private theorem n11823_0_0j8 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t8
private theorem n11823_0_0j9 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11823_0_0v (by simp) n11823_0_0t9
private theorem n11823_0_0j4 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11823_valid endpointValue11824_valid endpointPass11823_4
private theorem n11823_0_0j10 : SpanFeatureComponent (atomOwner ⟨11823,by decide⟩) 140 (⟨47052345,67108864,by decide,by decide⟩ : ℚ) (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11823_valid endpointValue11824_valid endpointPass11823_10
theorem atomReplay11823 : Numerics.SpanFeatureBounds (atomOwner ⟨11823,by decide⟩) (atomSpan ⟨11823,by decide⟩) (atomLeft ⟨11823,by decide⟩) (atomRight ⟨11823,by decide⟩) := by
  have hs : atomSpan ⟨11823,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11823,by decide⟩ = (⟨47052345,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11823,by decide⟩ = (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11823_0_0j0
  · exact n11823_0_0j1
  · exact n11823_0_0j2
  · exact n11823_0_0j3
  · exact n11823_0_0j4
  · exact n11823_0_0j5
  · exact n11823_0_0j6
  · exact n11823_0_0j7
  · exact n11823_0_0j8
  · exact n11823_0_0j9
  · exact n11823_0_0j10
private theorem n11824_0_0j0 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t0
private theorem n11824_0_0j1 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t1
private theorem n11824_0_0j2 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t2
private theorem n11824_0_0j3 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t3
private theorem n11824_0_0j5 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t5
private theorem n11824_0_0j6 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11824_0_0v (fun _ => activeSpan140) n11824_0_0t6
private theorem n11824_0_0j7 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t7
private theorem n11824_0_0j8 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t8
private theorem n11824_0_0j9 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11824_0_0v (by simp) n11824_0_0t9
private theorem n11824_0_0j4 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11824_valid endpointValue11825_valid endpointPass11824_4
private theorem n11824_0_0j10 : SpanFeatureComponent (atomOwner ⟨11824,by decide⟩) 140 (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11824_valid endpointValue11825_valid endpointPass11824_10
theorem atomReplay11824 : Numerics.SpanFeatureBounds (atomOwner ⟨11824,by decide⟩) (atomSpan ⟨11824,by decide⟩) (atomLeft ⟨11824,by decide⟩) (atomRight ⟨11824,by decide⟩) := by
  have hs : atomSpan ⟨11824,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11824,by decide⟩ = (⟨3970088857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11824,by decide⟩ = (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11824_0_0j0
  · exact n11824_0_0j1
  · exact n11824_0_0j2
  · exact n11824_0_0j3
  · exact n11824_0_0j4
  · exact n11824_0_0j5
  · exact n11824_0_0j6
  · exact n11824_0_0j7
  · exact n11824_0_0j8
  · exact n11824_0_0j9
  · exact n11824_0_0j10
private theorem n11825_0_0j0 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t0
private theorem n11825_0_0j1 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t1
private theorem n11825_0_0j2 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t2
private theorem n11825_0_0j3 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t3
private theorem n11825_0_0j5 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t5
private theorem n11825_0_0j6 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11825_0_0v (fun _ => activeSpan140) n11825_0_0t6
private theorem n11825_0_0j7 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t7
private theorem n11825_0_0j8 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t8
private theorem n11825_0_0j9 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11825_0_0v (by simp) n11825_0_0t9
private theorem n11825_0_0j4 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11825_valid endpointValue11826_valid endpointPass11825_4
private theorem n11825_0_0j10 : SpanFeatureComponent (atomOwner ⟨11825,by decide⟩) 140 (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) (⟨57439,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11825_valid endpointValue11826_valid endpointPass11825_10
theorem atomReplay11825 : Numerics.SpanFeatureBounds (atomOwner ⟨11825,by decide⟩) (atomSpan ⟨11825,by decide⟩) (atomLeft ⟨11825,by decide⟩) (atomRight ⟨11825,by decide⟩) := by
  have hs : atomSpan ⟨11825,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11825,by decide⟩ = (⟨31761089713,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11825,by decide⟩ = (⟨57439,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11825_0_0j0
  · exact n11825_0_0j1
  · exact n11825_0_0j2
  · exact n11825_0_0j3
  · exact n11825_0_0j4
  · exact n11825_0_0j5
  · exact n11825_0_0j6
  · exact n11825_0_0j7
  · exact n11825_0_0j8
  · exact n11825_0_0j9
  · exact n11825_0_0j10
private theorem n11826_0_0j0 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t0
private theorem n11826_0_0j1 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t1
private theorem n11826_0_0j2 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t2
private theorem n11826_0_0j3 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t3
private theorem n11826_0_0j5 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t5
private theorem n11826_0_0j6 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11826_0_0v (fun _ => activeSpan140) n11826_0_0t6
private theorem n11826_0_0j7 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t7
private theorem n11826_0_0j8 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t8
private theorem n11826_0_0j9 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11826_0_0v (by simp) n11826_0_0t9
private theorem n11826_0_0j4 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11826_valid endpointValue11827_valid endpointPass11826_4
private theorem n11826_0_0j10 : SpanFeatureComponent (atomOwner ⟨11826,by decide⟩) 140 (⟨57439,81920,by decide,by decide⟩ : ℚ) (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11826_valid endpointValue11827_valid endpointPass11826_10
theorem atomReplay11826 : Numerics.SpanFeatureBounds (atomOwner ⟨11826,by decide⟩) (atomSpan ⟨11826,by decide⟩) (atomLeft ⟨11826,by decide⟩) (atomRight ⟨11826,by decide⟩) := by
  have hs : atomSpan ⟨11826,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11826,by decide⟩ = (⟨57439,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11826,by decide⟩ = (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11826_0_0j0
  · exact n11826_0_0j1
  · exact n11826_0_0j2
  · exact n11826_0_0j3
  · exact n11826_0_0j4
  · exact n11826_0_0j5
  · exact n11826_0_0j6
  · exact n11826_0_0j7
  · exact n11826_0_0j8
  · exact n11826_0_0j9
  · exact n11826_0_0j10
private theorem n11827_0_0j0 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t0
private theorem n11827_0_0j1 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t1
private theorem n11827_0_0j2 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t2
private theorem n11827_0_0j3 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t3
private theorem n11827_0_0j5 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t5
private theorem n11827_0_0j6 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11827_0_0v (fun _ => activeSpan140) n11827_0_0t6
private theorem n11827_0_0j7 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t7
private theorem n11827_0_0j8 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t8
private theorem n11827_0_0j9 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11827_0_0v (by simp) n11827_0_0t9
private theorem n11827_0_0j4 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11827_valid endpointValue11828_valid endpointPass11827_4
private theorem n11827_0_0j10 : SpanFeatureComponent (atomOwner ⟨11827,by decide⟩) 140 (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11827_valid endpointValue11828_valid endpointPass11827_10
theorem atomReplay11827 : Numerics.SpanFeatureBounds (atomOwner ⟨11827,by decide⟩) (atomSpan ⟨11827,by decide⟩) (atomLeft ⟨11827,by decide⟩) (atomRight ⟨11827,by decide⟩) := by
  have hs : atomSpan ⟨11827,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11827,by decide⟩ = (⟨31761850031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11827,by decide⟩ = (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11827_0_0j0
  · exact n11827_0_0j1
  · exact n11827_0_0j2
  · exact n11827_0_0j3
  · exact n11827_0_0j4
  · exact n11827_0_0j5
  · exact n11827_0_0j6
  · exact n11827_0_0j7
  · exact n11827_0_0j8
  · exact n11827_0_0j9
  · exact n11827_0_0j10
private theorem n11828_0_0j0 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t0
private theorem n11828_0_0j1 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t1
private theorem n11828_0_0j2 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t2
private theorem n11828_0_0j3 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t3
private theorem n11828_0_0j5 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t5
private theorem n11828_0_0j6 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11828_0_0v (fun _ => activeSpan140) n11828_0_0t6
private theorem n11828_0_0j7 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t7
private theorem n11828_0_0j8 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t8
private theorem n11828_0_0j9 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11828_0_0v (by simp) n11828_0_0t9
private theorem n11828_0_0j4 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11828_valid endpointValue11829_valid endpointPass11828_4
private theorem n11828_0_0j10 : SpanFeatureComponent (atomOwner ⟨11828,by decide⟩) 140 (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11828_valid endpointValue11829_valid endpointPass11828_10
theorem atomReplay11828 : Numerics.SpanFeatureBounds (atomOwner ⟨11828,by decide⟩) (atomSpan ⟨11828,by decide⟩) (atomLeft ⟨11828,by decide⟩) (atomRight ⟨11828,by decide⟩) := by
  have hs : atomSpan ⟨11828,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11828,by decide⟩ = (⟨794055787,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11828,by decide⟩ = (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11828_0_0j0
  · exact n11828_0_0j1
  · exact n11828_0_0j2
  · exact n11828_0_0j3
  · exact n11828_0_0j4
  · exact n11828_0_0j5
  · exact n11828_0_0j6
  · exact n11828_0_0j7
  · exact n11828_0_0j8
  · exact n11828_0_0j9
  · exact n11828_0_0j10
private theorem n11829_0_0j0 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t0
private theorem n11829_0_0j1 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t1
private theorem n11829_0_0j2 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t2
private theorem n11829_0_0j3 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t3
private theorem n11829_0_0j5 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t5
private theorem n11829_0_0j6 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11829_0_0v (fun _ => activeSpan140) n11829_0_0t6
private theorem n11829_0_0j7 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t7
private theorem n11829_0_0j8 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t8
private theorem n11829_0_0j9 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11829_0_0v (by simp) n11829_0_0t9
private theorem n11829_0_0j4 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11829_valid endpointValue11830_valid endpointPass11829_4
private theorem n11829_0_0j10 : SpanFeatureComponent (atomOwner ⟨11829,by decide⟩) 140 (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) (⟨496296827,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11829_valid endpointValue11830_valid endpointPass11829_10
theorem atomReplay11829 : Numerics.SpanFeatureBounds (atomOwner ⟨11829,by decide⟩) (atomSpan ⟨11829,by decide⟩) (atomLeft ⟨11829,by decide⟩) (atomRight ⟨11829,by decide⟩) := by
  have hs : atomSpan ⟨11829,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11829,by decide⟩ = (⟨1176393103,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11829,by decide⟩ = (⟨496296827,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11829_0_0j0
  · exact n11829_0_0j1
  · exact n11829_0_0j2
  · exact n11829_0_0j3
  · exact n11829_0_0j4
  · exact n11829_0_0j5
  · exact n11829_0_0j6
  · exact n11829_0_0j7
  · exact n11829_0_0j8
  · exact n11829_0_0j9
  · exact n11829_0_0j10
private theorem n11830_0_0j0 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t0
private theorem n11830_0_0j1 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t1
private theorem n11830_0_0j2 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t2
private theorem n11830_0_0j3 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t3
private theorem n11830_0_0j5 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t5
private theorem n11830_0_0j6 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11830_0_0v (fun _ => activeSpan140) n11830_0_0t6
private theorem n11830_0_0j7 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t7
private theorem n11830_0_0j8 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t8
private theorem n11830_0_0j9 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11830_0_0v (by simp) n11830_0_0t9
private theorem n11830_0_0j4 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11830_valid endpointValue11831_valid endpointPass11830_4
private theorem n11830_0_0j10 : SpanFeatureComponent (atomOwner ⟨11830,by decide⟩) 140 (⟨496296827,707788800,by decide,by decide⟩ : ℚ) (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11830_valid endpointValue11831_valid endpointPass11830_10
theorem atomReplay11830 : Numerics.SpanFeatureBounds (atomOwner ⟨11830,by decide⟩) (atomSpan ⟨11830,by decide⟩) (atomLeft ⟨11830,by decide⟩) (atomRight ⟨11830,by decide⟩) := by
  have hs : atomSpan ⟨11830,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11830,by decide⟩ = (⟨496296827,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11830,by decide⟩ = (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11830_0_0j0
  · exact n11830_0_0j1
  · exact n11830_0_0j2
  · exact n11830_0_0j3
  · exact n11830_0_0j4
  · exact n11830_0_0j5
  · exact n11830_0_0j6
  · exact n11830_0_0j7
  · exact n11830_0_0j8
  · exact n11830_0_0j9
  · exact n11830_0_0j10
private theorem n11831_0_0j0 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t0
private theorem n11831_0_0j1 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t1
private theorem n11831_0_0j2 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t2
private theorem n11831_0_0j3 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t3
private theorem n11831_0_0j5 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t5
private theorem n11831_0_0j6 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11831_0_0v (fun _ => activeSpan140) n11831_0_0t6
private theorem n11831_0_0j7 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t7
private theorem n11831_0_0j8 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t8
private theorem n11831_0_0j9 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11831_0_0v (by simp) n11831_0_0t9
private theorem n11831_0_0j4 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11831_valid endpointValue11832_valid endpointPass11831_4
private theorem n11831_0_0j10 : SpanFeatureComponent (atomOwner ⟨11831,by decide⟩) 140 (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) (⟨147054471,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11831_valid endpointValue11832_valid endpointPass11831_10
theorem atomReplay11831 : Numerics.SpanFeatureBounds (atomOwner ⟨11831,by decide⟩) (atomSpan ⟨11831,by decide⟩) (atomLeft ⟨11831,by decide⟩) (atomRight ⟨11831,by decide⟩) := by
  have hs : atomSpan ⟨11831,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11831,by decide⟩ = (⟨6352676183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11831,by decide⟩ = (⟨147054471,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11831_0_0j0
  · exact n11831_0_0j1
  · exact n11831_0_0j2
  · exact n11831_0_0j3
  · exact n11831_0_0j4
  · exact n11831_0_0j5
  · exact n11831_0_0j6
  · exact n11831_0_0j7
  · exact n11831_0_0j8
  · exact n11831_0_0j9
  · exact n11831_0_0j10
private theorem n11832_0_0j0 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t0
private theorem n11832_0_0j1 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t1
private theorem n11832_0_0j2 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t2
private theorem n11832_0_0j3 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t3
private theorem n11832_0_0j5 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t5
private theorem n11832_0_0j6 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11832_0_0v (fun _ => activeSpan140) n11832_0_0t6
private theorem n11832_0_0j7 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t7
private theorem n11832_0_0j8 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t8
private theorem n11832_0_0j9 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11832_0_0v (by simp) n11832_0_0t9
private theorem n11832_0_0j4 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11832_valid endpointValue11833_valid endpointPass11832_4
private theorem n11832_0_0j10 : SpanFeatureComponent (atomOwner ⟨11832,by decide⟩) 140 (⟨147054471,209715200,by decide,by decide⟩ : ℚ) (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11832_valid endpointValue11833_valid endpointPass11832_10
theorem atomReplay11832 : Numerics.SpanFeatureBounds (atomOwner ⟨11832,by decide⟩) (atomSpan ⟨11832,by decide⟩) (atomLeft ⟨11832,by decide⟩) (atomRight ⟨11832,by decide⟩) := by
  have hs : atomSpan ⟨11832,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11832,by decide⟩ = (⟨147054471,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11832,by decide⟩ = (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11832_0_0j0
  · exact n11832_0_0j1
  · exact n11832_0_0j2
  · exact n11832_0_0j3
  · exact n11832_0_0j4
  · exact n11832_0_0j5
  · exact n11832_0_0j6
  · exact n11832_0_0j7
  · exact n11832_0_0j8
  · exact n11832_0_0j9
  · exact n11832_0_0j10
private theorem n11833_0_0j0 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t0
private theorem n11833_0_0j1 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t1
private theorem n11833_0_0j2 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t2
private theorem n11833_0_0j3 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t3
private theorem n11833_0_0j5 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t5
private theorem n11833_0_0j6 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11833_0_0v (fun _ => activeSpan140) n11833_0_0t6
private theorem n11833_0_0j7 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t7
private theorem n11833_0_0j8 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t8
private theorem n11833_0_0j9 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11833_0_0v (by simp) n11833_0_0t9
private theorem n11833_0_0j4 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11833_valid endpointValue11834_valid endpointPass11833_4
private theorem n11833_0_0j10 : SpanFeatureComponent (atomOwner ⟨11833,by decide⟩) 140 (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) (⟨62040113,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11833_valid endpointValue11834_valid endpointPass11833_10
theorem atomReplay11833 : Numerics.SpanFeatureBounds (atomOwner ⟨11833,by decide⟩) (atomSpan ⟨11833,by decide⟩) (atomLeft ⟨11833,by decide⟩) (atomRight ⟨11833,by decide⟩) := by
  have hs : atomSpan ⟨11833,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11833,by decide⟩ = (⟨6352830277,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11833,by decide⟩ = (⟨62040113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11833_0_0j0
  · exact n11833_0_0j1
  · exact n11833_0_0j2
  · exact n11833_0_0j3
  · exact n11833_0_0j4
  · exact n11833_0_0j5
  · exact n11833_0_0j6
  · exact n11833_0_0j7
  · exact n11833_0_0j8
  · exact n11833_0_0j9
  · exact n11833_0_0j10
private theorem n11834_0_0j0 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t0
private theorem n11834_0_0j1 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t1
private theorem n11834_0_0j2 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t2
private theorem n11834_0_0j3 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t3
private theorem n11834_0_0j5 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t5
private theorem n11834_0_0j6 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11834_0_0v (fun _ => activeSpan140) n11834_0_0t6
private theorem n11834_0_0j7 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t7
private theorem n11834_0_0j8 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t8
private theorem n11834_0_0j9 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11834_0_0v (by simp) n11834_0_0t9
private theorem n11834_0_0j4 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11834_valid endpointValue11835_valid endpointPass11834_4
private theorem n11834_0_0j10 : SpanFeatureComponent (atomOwner ⟨11834,by decide⟩) 140 (⟨62040113,88473600,by decide,by decide⟩ : ℚ) (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11834_valid endpointValue11835_valid endpointPass11834_10
theorem atomReplay11834 : Numerics.SpanFeatureBounds (atomOwner ⟨11834,by decide⟩) (atomSpan ⟨11834,by decide⟩) (atomLeft ⟨11834,by decide⟩) (atomRight ⟨11834,by decide⟩) := by
  have hs : atomSpan ⟨11834,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11834,by decide⟩ = (⟨62040113,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11834,by decide⟩ = (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11834_0_0j0
  · exact n11834_0_0j1
  · exact n11834_0_0j2
  · exact n11834_0_0j3
  · exact n11834_0_0j4
  · exact n11834_0_0j5
  · exact n11834_0_0j6
  · exact n11834_0_0j7
  · exact n11834_0_0j8
  · exact n11834_0_0j9
  · exact n11834_0_0j10
private theorem n11835_0_0j0 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t0
private theorem n11835_0_0j1 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t1
private theorem n11835_0_0j2 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t2
private theorem n11835_0_0j3 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t3
private theorem n11835_0_0j5 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t5
private theorem n11835_0_0j6 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11835_0_0v (fun _ => activeSpan140) n11835_0_0t6
private theorem n11835_0_0j7 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t7
private theorem n11835_0_0j8 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t8
private theorem n11835_0_0j9 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11835_0_0v (by simp) n11835_0_0t9
private theorem n11835_0_0j4 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11835_valid endpointValue11836_valid endpointPass11835_4
private theorem n11835_0_0j10 : SpanFeatureComponent (atomOwner ⟨11835,by decide⟩) 140 (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11835_valid endpointValue11836_valid endpointPass11835_10
theorem atomReplay11835 : Numerics.SpanFeatureBounds (atomOwner ⟨11835,by decide⟩) (atomSpan ⟨11835,by decide⟩) (atomLeft ⟨11835,by decide⟩) (atomRight ⟨11835,by decide⟩) := by
  have hs : atomSpan ⟨11835,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11835,by decide⟩ = (⟨1176478709,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11835,by decide⟩ = (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11835_0_0j0
  · exact n11835_0_0j1
  · exact n11835_0_0j2
  · exact n11835_0_0j3
  · exact n11835_0_0j4
  · exact n11835_0_0j5
  · exact n11835_0_0j6
  · exact n11835_0_0j7
  · exact n11835_0_0j8
  · exact n11835_0_0j9
  · exact n11835_0_0j10
private theorem n11836_0_0j0 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t0
private theorem n11836_0_0j1 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t1
private theorem n11836_0_0j2 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t2
private theorem n11836_0_0j3 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t3
private theorem n11836_0_0j5 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t5
private theorem n11836_0_0j6 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11836_0_0v (fun _ => activeSpan140) n11836_0_0t6
private theorem n11836_0_0j7 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t7
private theorem n11836_0_0j8 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t8
private theorem n11836_0_0j9 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11836_0_0v (by simp) n11836_0_0t9
private theorem n11836_0_0j4 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11836_valid endpointValue11837_valid endpointPass11836_4
private theorem n11836_0_0j10 : SpanFeatureComponent (atomOwner ⟨11836,by decide⟩) 140 (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11836_valid endpointValue11837_valid endpointPass11836_10
theorem atomReplay11836 : Numerics.SpanFeatureBounds (atomOwner ⟨11836,by decide⟩) (atomSpan ⟨11836,by decide⟩) (atomLeft ⟨11836,by decide⟩) (atomRight ⟨11836,by decide⟩) := by
  have hs : atomSpan ⟨11836,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11836,by decide⟩ = (⟨794132831,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11836,by decide⟩ = (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11836_0_0j0
  · exact n11836_0_0j1
  · exact n11836_0_0j2
  · exact n11836_0_0j3
  · exact n11836_0_0j4
  · exact n11836_0_0j5
  · exact n11836_0_0j6
  · exact n11836_0_0j7
  · exact n11836_0_0j8
  · exact n11836_0_0j9
  · exact n11836_0_0j10
private theorem n11837_0_0j0 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t0
private theorem n11837_0_0j1 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t1
private theorem n11837_0_0j2 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t2
private theorem n11837_0_0j3 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t3
private theorem n11837_0_0j5 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t5
private theorem n11837_0_0j6 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11837_0_0v (fun _ => activeSpan140) n11837_0_0t6
private theorem n11837_0_0j7 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t7
private theorem n11837_0_0j8 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t8
private theorem n11837_0_0j9 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11837_0_0v (by simp) n11837_0_0t9
private theorem n11837_0_0j4 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11837_valid endpointValue11838_valid endpointPass11837_4
private theorem n11837_0_0j10 : SpanFeatureComponent (atomOwner ⟨11837,by decide⟩) 140 (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) (⟨3676631,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11837_valid endpointValue11838_valid endpointPass11837_10
theorem atomReplay11837 : Numerics.SpanFeatureBounds (atomOwner ⟨11837,by decide⟩) (atomSpan ⟨11837,by decide⟩) (atomLeft ⟨11837,by decide⟩) (atomRight ⟨11837,by decide⟩) := by
  have hs : atomSpan ⟨11837,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11837,by decide⟩ = (⟨31765702141,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11837,by decide⟩ = (⟨3676631,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11837_0_0j0
  · exact n11837_0_0j1
  · exact n11837_0_0j2
  · exact n11837_0_0j3
  · exact n11837_0_0j4
  · exact n11837_0_0j5
  · exact n11837_0_0j6
  · exact n11837_0_0j7
  · exact n11837_0_0j8
  · exact n11837_0_0j9
  · exact n11837_0_0j10
private theorem n11838_0_0j0 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t0
private theorem n11838_0_0j1 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t1
private theorem n11838_0_0j2 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t2
private theorem n11838_0_0j3 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t3
private theorem n11838_0_0j5 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t5
private theorem n11838_0_0j6 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11838_0_0v (fun _ => activeSpan140) n11838_0_0t6
private theorem n11838_0_0j7 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t7
private theorem n11838_0_0j8 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t8
private theorem n11838_0_0j9 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11838_0_0v (by simp) n11838_0_0t9
private theorem n11838_0_0j4 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11838_valid endpointValue11839_valid endpointPass11838_4
private theorem n11838_0_0j10 : SpanFeatureComponent (atomOwner ⟨11838,by decide⟩) 140 (⟨3676631,5242880,by decide,by decide⟩ : ℚ) (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11838_valid endpointValue11839_valid endpointPass11838_10
theorem atomReplay11838 : Numerics.SpanFeatureBounds (atomOwner ⟨11838,by decide⟩) (atomSpan ⟨11838,by decide⟩) (atomLeft ⟨11838,by decide⟩) (atomRight ⟨11838,by decide⟩) := by
  have hs : atomSpan ⟨11838,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11838,by decide⟩ = (⟨3676631,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11838,by decide⟩ = (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11838_0_0j0
  · exact n11838_0_0j1
  · exact n11838_0_0j2
  · exact n11838_0_0j3
  · exact n11838_0_0j4
  · exact n11838_0_0j5
  · exact n11838_0_0j6
  · exact n11838_0_0j7
  · exact n11838_0_0j8
  · exact n11838_0_0j9
  · exact n11838_0_0j10
private theorem n11839_0_0j0 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t0
private theorem n11839_0_0j1 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t1
private theorem n11839_0_0j2 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t2
private theorem n11839_0_0j3 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t3
private theorem n11839_0_0j5 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t5
private theorem n11839_0_0j6 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11839_0_0v (fun _ => activeSpan140) n11839_0_0t6
private theorem n11839_0_0j7 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t7
private theorem n11839_0_0j8 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t8
private theorem n11839_0_0j9 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11839_0_0v (by simp) n11839_0_0t9
private theorem n11839_0_0j4 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11839_valid endpointValue11840_valid endpointPass11839_4
private theorem n11839_0_0j10 : SpanFeatureComponent (atomOwner ⟨11839,by decide⟩) 140 (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11839_valid endpointValue11840_valid endpointPass11839_10
theorem atomReplay11839 : Numerics.SpanFeatureBounds (atomOwner ⟨11839,by decide⟩) (atomSpan ⟨11839,by decide⟩) (atomLeft ⟨11839,by decide⟩) (atomRight ⟨11839,by decide⟩) := by
  have hs : atomSpan ⟨11839,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11839,by decide⟩ = (⟨31766482331,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11839,by decide⟩ = (⟨3970859201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11839_0_0j0
  · exact n11839_0_0j1
  · exact n11839_0_0j2
  · exact n11839_0_0j3
  · exact n11839_0_0j4
  · exact n11839_0_0j5
  · exact n11839_0_0j6
  · exact n11839_0_0j7
  · exact n11839_0_0j8
  · exact n11839_0_0j9
  · exact n11839_0_0j10

theorem replayPart369 : CoversIndices AtomReplayed 11808 11840 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11808 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11808
  · intro h
    exact atomReplay11809
  · intro h
    exact atomReplay11810
  · intro h
    exact atomReplay11811
  · intro h
    exact atomReplay11812
  · intro h
    exact atomReplay11813
  · intro h
    exact atomReplay11814
  · intro h
    exact atomReplay11815
  · intro h
    exact atomReplay11816
  · intro h
    exact atomReplay11817
  · intro h
    exact atomReplay11818
  · intro h
    exact atomReplay11819
  · intro h
    exact atomReplay11820
  · intro h
    exact atomReplay11821
  · intro h
    exact atomReplay11822
  · intro h
    exact atomReplay11823
  · intro h
    exact atomReplay11824
  · intro h
    exact atomReplay11825
  · intro h
    exact atomReplay11826
  · intro h
    exact atomReplay11827
  · intro h
    exact atomReplay11828
  · intro h
    exact atomReplay11829
  · intro h
    exact atomReplay11830
  · intro h
    exact atomReplay11831
  · intro h
    exact atomReplay11832
  · intro h
    exact atomReplay11833
  · intro h
    exact atomReplay11834
  · intro h
    exact atomReplay11835
  · intro h
    exact atomReplay11836
  · intro h
    exact atomReplay11837
  · intro h
    exact atomReplay11838
  · intro h
    exact atomReplay11839
end Frankl.CertificateFeature
