import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part388
import Frankl.CertificateFeatureReplay.Part386
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n12416_0_0j0 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t0
private theorem n12416_0_0j1 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t1
private theorem n12416_0_0j2 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t2
private theorem n12416_0_0j3 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t3
private theorem n12416_0_0j5 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t5
private theorem n12416_0_0j6 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12416_0_0v (fun _ => activeSpan141) n12416_0_0t6
private theorem n12416_0_0j7 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t7
private theorem n12416_0_0j8 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t8
private theorem n12416_0_0j9 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12416_0_0v (by simp) n12416_0_0t9
private theorem n12416_0_0j4 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12416_valid endpointValue12417_valid endpointPass12416_4
private theorem n12416_0_0j10 : SpanFeatureComponent (atomOwner ⟨12416,by decide⟩) 141 (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12416_valid endpointValue12417_valid endpointPass12416_10
theorem atomReplay12416 : Numerics.SpanFeatureBounds (atomOwner ⟨12416,by decide⟩) (atomSpan ⟨12416,by decide⟩) (atomLeft ⟨12416,by decide⟩) (atomRight ⟨12416,by decide⟩) := by
  have hs : atomSpan ⟨12416,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12416,by decide⟩ = (⟨31997720231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12416,by decide⟩ = (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12416_0_0j0
  · exact n12416_0_0j1
  · exact n12416_0_0j2
  · exact n12416_0_0j3
  · exact n12416_0_0j4
  · exact n12416_0_0j5
  · exact n12416_0_0j6
  · exact n12416_0_0j7
  · exact n12416_0_0j8
  · exact n12416_0_0j9
  · exact n12416_0_0j10
private theorem n12417_0_0j0 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t0
private theorem n12417_0_0j1 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t1
private theorem n12417_0_0j2 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t2
private theorem n12417_0_0j3 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t3
private theorem n12417_0_0j5 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t5
private theorem n12417_0_0j6 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12417_0_0v (fun _ => activeSpan141) n12417_0_0t6
private theorem n12417_0_0j7 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t7
private theorem n12417_0_0j8 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t8
private theorem n12417_0_0j9 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12417_0_0v (by simp) n12417_0_0t9
private theorem n12417_0_0j4 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12417_valid endpointValue12418_valid endpointPass12417_4
private theorem n12417_0_0j10 : SpanFeatureComponent (atomOwner ⟨12417,by decide⟩) 141 (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12417_valid endpointValue12418_valid endpointPass12417_10
theorem atomReplay12417 : Numerics.SpanFeatureBounds (atomOwner ⟨12417,by decide⟩) (atomSpan ⟨12417,by decide⟩) (atomLeft ⟨12417,by decide⟩) (atomRight ⟨12417,by decide⟩) := by
  have hs : atomSpan ⟨12417,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12417,by decide⟩ = (⟨3999765059,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12417,by decide⟩ = (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12417_0_0j0
  · exact n12417_0_0j1
  · exact n12417_0_0j2
  · exact n12417_0_0j3
  · exact n12417_0_0j4
  · exact n12417_0_0j5
  · exact n12417_0_0j6
  · exact n12417_0_0j7
  · exact n12417_0_0j8
  · exact n12417_0_0j9
  · exact n12417_0_0j10
private theorem n12418_0_0j0 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t0
private theorem n12418_0_0j1 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t1
private theorem n12418_0_0j2 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t2
private theorem n12418_0_0j3 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t3
private theorem n12418_0_0j5 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t5
private theorem n12418_0_0j6 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12418_0_0v (fun _ => activeSpan141) n12418_0_0t6
private theorem n12418_0_0j7 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t7
private theorem n12418_0_0j8 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t8
private theorem n12418_0_0j9 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12418_0_0v (by simp) n12418_0_0t9
private theorem n12418_0_0j4 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12418_valid endpointValue12419_valid endpointPass12418_4
private theorem n12418_0_0j10 : SpanFeatureComponent (atomOwner ⟨12418,by decide⟩) 141 (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) (⟨499983173,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12418_valid endpointValue12419_valid endpointPass12418_10
theorem atomReplay12418 : Numerics.SpanFeatureBounds (atomOwner ⟨12418,by decide⟩) (atomSpan ⟨12418,by decide⟩) (atomLeft ⟨12418,by decide⟩) (atomRight ⟨12418,by decide⟩) := by
  have hs : atomSpan ⟨12418,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12418,by decide⟩ = (⟨1185130423,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12418,by decide⟩ = (⟨499983173,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12418_0_0j0
  · exact n12418_0_0j1
  · exact n12418_0_0j2
  · exact n12418_0_0j3
  · exact n12418_0_0j4
  · exact n12418_0_0j5
  · exact n12418_0_0j6
  · exact n12418_0_0j7
  · exact n12418_0_0j8
  · exact n12418_0_0j9
  · exact n12418_0_0j10
private theorem n12419_0_0j0 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t0
private theorem n12419_0_0j1 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t1
private theorem n12419_0_0j2 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t2
private theorem n12419_0_0j3 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t3
private theorem n12419_0_0j5 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t5
private theorem n12419_0_0j6 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12419_0_0v (fun _ => activeSpan141) n12419_0_0t6
private theorem n12419_0_0j7 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t7
private theorem n12419_0_0j8 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t8
private theorem n12419_0_0j9 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12419_0_0v (by simp) n12419_0_0t9
private theorem n12419_0_0j4 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12419_valid endpointValue12420_valid endpointPass12419_4
private theorem n12419_0_0j10 : SpanFeatureComponent (atomOwner ⟨12419,by decide⟩) 141 (⟨499983173,707788800,by decide,by decide⟩ : ℚ) (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12419_valid endpointValue12420_valid endpointPass12419_10
theorem atomReplay12419 : Numerics.SpanFeatureBounds (atomOwner ⟨12419,by decide⟩) (atomSpan ⟨12419,by decide⟩) (atomLeft ⟨12419,by decide⟩) (atomRight ⟨12419,by decide⟩) := by
  have hs : atomSpan ⟨12419,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12419,by decide⟩ = (⟨499983173,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12419,by decide⟩ = (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12419_0_0j0
  · exact n12419_0_0j1
  · exact n12419_0_0j2
  · exact n12419_0_0j3
  · exact n12419_0_0j4
  · exact n12419_0_0j5
  · exact n12419_0_0j6
  · exact n12419_0_0j7
  · exact n12419_0_0j8
  · exact n12419_0_0j9
  · exact n12419_0_0j10
private theorem n12420_0_0j0 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t0
private theorem n12420_0_0j1 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t1
private theorem n12420_0_0j2 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t2
private theorem n12420_0_0j3 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t3
private theorem n12420_0_0j5 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t5
private theorem n12420_0_0j6 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12420_0_0v (fun _ => activeSpan141) n12420_0_0t6
private theorem n12420_0_0j7 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t7
private theorem n12420_0_0j8 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t8
private theorem n12420_0_0j9 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12420_0_0v (by simp) n12420_0_0t9
private theorem n12420_0_0j4 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12420_valid endpointValue12421_valid endpointPass12420_4
private theorem n12420_0_0j10 : SpanFeatureComponent (atomOwner ⟨12420,by decide⟩) 141 (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) (⟨148146891,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12420_valid endpointValue12421_valid endpointPass12420_10
theorem atomReplay12420 : Numerics.SpanFeatureBounds (atomOwner ⟨12420,by decide⟩) (atomSpan ⟨12420,by decide⟩) (atomLeft ⟨12420,by decide⟩) (atomRight ⟨12420,by decide⟩) := by
  have hs : atomSpan ⟨12420,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12420,by decide⟩ = (⟨31999325419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12420,by decide⟩ = (⟨148146891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12420_0_0j0
  · exact n12420_0_0j1
  · exact n12420_0_0j2
  · exact n12420_0_0j3
  · exact n12420_0_0j4
  · exact n12420_0_0j5
  · exact n12420_0_0j6
  · exact n12420_0_0j7
  · exact n12420_0_0j8
  · exact n12420_0_0j9
  · exact n12420_0_0j10
private theorem n12421_0_0j0 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t0
private theorem n12421_0_0j1 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t1
private theorem n12421_0_0j2 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t2
private theorem n12421_0_0j3 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t3
private theorem n12421_0_0j5 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t5
private theorem n12421_0_0j6 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12421_0_0v (fun _ => activeSpan141) n12421_0_0t6
private theorem n12421_0_0j7 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t7
private theorem n12421_0_0j8 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t8
private theorem n12421_0_0j9 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12421_0_0v (by simp) n12421_0_0t9
private theorem n12421_0_0j4 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12421_valid endpointValue12422_valid endpointPass12421_4
private theorem n12421_0_0j10 : SpanFeatureComponent (atomOwner ⟨12421,by decide⟩) 141 (⟨148146891,209715200,by decide,by decide⟩ : ℚ) (⟨7812631,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12421_valid endpointValue12422_valid endpointPass12421_10
theorem atomReplay12421 : Numerics.SpanFeatureBounds (atomOwner ⟨12421,by decide⟩) (atomSpan ⟨12421,by decide⟩) (atomLeft ⟨12421,by decide⟩) (atomRight ⟨12421,by decide⟩) := by
  have hs : atomSpan ⟨12421,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12421,by decide⟩ = (⟨148146891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12421,by decide⟩ = (⟨7812631,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12421_0_0j0
  · exact n12421_0_0j1
  · exact n12421_0_0j2
  · exact n12421_0_0j3
  · exact n12421_0_0j4
  · exact n12421_0_0j5
  · exact n12421_0_0j6
  · exact n12421_0_0j7
  · exact n12421_0_0j8
  · exact n12421_0_0j9
  · exact n12421_0_0j10
private theorem n12422_0_0j0 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t0
private theorem n12422_0_0j1 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t1
private theorem n12422_0_0j2 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t2
private theorem n12422_0_0j3 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t3
private theorem n12422_0_0j5 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t5
private theorem n12422_0_0j6 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12422_0_0v (fun _ => activeSpan141) n12422_0_0t6
private theorem n12422_0_0j7 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t7
private theorem n12422_0_0j8 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t8
private theorem n12422_0_0j9 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12422_0_0v (by simp) n12422_0_0t9
private theorem n12422_0_0j4 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12422_valid endpointValue12423_valid endpointPass12422_4
private theorem n12422_0_0j10 : SpanFeatureComponent (atomOwner ⟨12422,by decide⟩) 141 (⟨7812631,11059200,by decide,by decide⟩ : ℚ) (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12422_valid endpointValue12423_valid endpointPass12422_10
theorem atomReplay12422 : Numerics.SpanFeatureBounds (atomOwner ⟨12422,by decide⟩) (atomSpan ⟨12422,by decide⟩) (atomLeft ⟨12422,by decide⟩) (atomRight ⟨12422,by decide⟩) := by
  have hs : atomSpan ⟨12422,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12422,by decide⟩ = (⟨7812631,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12422,by decide⟩ = (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12422_0_0j0
  · exact n12422_0_0j1
  · exact n12422_0_0j2
  · exact n12422_0_0j3
  · exact n12422_0_0j4
  · exact n12422_0_0j5
  · exact n12422_0_0j6
  · exact n12422_0_0j7
  · exact n12422_0_0j8
  · exact n12422_0_0j9
  · exact n12422_0_0j10
private theorem n12423_0_0j0 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t0
private theorem n12423_0_0j1 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t1
private theorem n12423_0_0j2 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t2
private theorem n12423_0_0j3 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t3
private theorem n12423_0_0j5 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t5
private theorem n12423_0_0j6 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12423_0_0v (fun _ => activeSpan141) n12423_0_0t6
private theorem n12423_0_0j7 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t7
private theorem n12423_0_0j8 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t8
private theorem n12423_0_0j9 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12423_0_0v (by simp) n12423_0_0t9
private theorem n12423_0_0j4 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12423_valid endpointValue12424_valid endpointPass12423_4
private theorem n12423_0_0j10 : SpanFeatureComponent (atomOwner ⟨12423,by decide⟩) 141 (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12423_valid endpointValue12424_valid endpointPass12423_10
theorem atomReplay12423 : Numerics.SpanFeatureBounds (atomOwner ⟨12423,by decide⟩) (atomSpan ⟨12423,by decide⟩) (atomLeft ⟨12423,by decide⟩) (atomRight ⟨12423,by decide⟩) := by
  have hs : atomSpan ⟨12423,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12423,by decide⟩ = (⟨4000168423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12423,by decide⟩ = (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12423_0_0j0
  · exact n12423_0_0j1
  · exact n12423_0_0j2
  · exact n12423_0_0j3
  · exact n12423_0_0j4
  · exact n12423_0_0j5
  · exact n12423_0_0j6
  · exact n12423_0_0j7
  · exact n12423_0_0j8
  · exact n12423_0_0j9
  · exact n12423_0_0j10
private theorem n12424_0_0j0 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t0
private theorem n12424_0_0j1 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t1
private theorem n12424_0_0j2 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t2
private theorem n12424_0_0j3 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t3
private theorem n12424_0_0j5 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t5
private theorem n12424_0_0j6 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12424_0_0v (fun _ => activeSpan141) n12424_0_0t6
private theorem n12424_0_0j7 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t7
private theorem n12424_0_0j8 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t8
private theorem n12424_0_0j9 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12424_0_0v (by simp) n12424_0_0t9
private theorem n12424_0_0j4 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12424_valid endpointValue12425_valid endpointPass12424_4
private theorem n12424_0_0j10 : SpanFeatureComponent (atomOwner ⟨12424,by decide⟩) 141 (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) (⟨18519769,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12424_valid endpointValue12425_valid endpointPass12424_10
theorem atomReplay12424 : Numerics.SpanFeatureBounds (atomOwner ⟨12424,by decide⟩) (atomSpan ⟨12424,by decide⟩) (atomLeft ⟨12424,by decide⟩) (atomRight ⟨12424,by decide⟩) := by
  have hs : atomSpan ⟨12424,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12424,by decide⟩ = (⟨32001753781,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12424,by decide⟩ = (⟨18519769,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12424_0_0j0
  · exact n12424_0_0j1
  · exact n12424_0_0j2
  · exact n12424_0_0j3
  · exact n12424_0_0j4
  · exact n12424_0_0j5
  · exact n12424_0_0j6
  · exact n12424_0_0j7
  · exact n12424_0_0j8
  · exact n12424_0_0j9
  · exact n12424_0_0j10
private theorem n12425_0_0j0 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t0
private theorem n12425_0_0j1 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t1
private theorem n12425_0_0j2 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t2
private theorem n12425_0_0j3 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t3
private theorem n12425_0_0j5 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t5
private theorem n12425_0_0j6 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12425_0_0v (fun _ => activeSpan141) n12425_0_0t6
private theorem n12425_0_0j7 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t7
private theorem n12425_0_0j8 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t8
private theorem n12425_0_0j9 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12425_0_0v (by simp) n12425_0_0t9
private theorem n12425_0_0j4 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12425_valid endpointValue12426_valid endpointPass12425_4
private theorem n12425_0_0j10 : SpanFeatureComponent (atomOwner ⟨12425,by decide⟩) 141 (⟨18519769,26214400,by decide,by decide⟩ : ℚ) (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12425_valid endpointValue12426_valid endpointPass12425_10
theorem atomReplay12425 : Numerics.SpanFeatureBounds (atomOwner ⟨12425,by decide⟩) (atomSpan ⟨12425,by decide⟩) (atomLeft ⟨12425,by decide⟩) (atomRight ⟨12425,by decide⟩) := by
  have hs : atomSpan ⟨12425,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12425,by decide⟩ = (⟨18519769,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12425,by decide⟩ = (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12425_0_0j0
  · exact n12425_0_0j1
  · exact n12425_0_0j2
  · exact n12425_0_0j3
  · exact n12425_0_0j4
  · exact n12425_0_0j5
  · exact n12425_0_0j6
  · exact n12425_0_0j7
  · exact n12425_0_0j8
  · exact n12425_0_0j9
  · exact n12425_0_0j10
private theorem n12426_0_0j0 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t0
private theorem n12426_0_0j1 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t1
private theorem n12426_0_0j2 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t2
private theorem n12426_0_0j3 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t3
private theorem n12426_0_0j5 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t5
private theorem n12426_0_0j6 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12426_0_0v (fun _ => activeSpan141) n12426_0_0t6
private theorem n12426_0_0j7 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t7
private theorem n12426_0_0j8 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t8
private theorem n12426_0_0j9 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12426_0_0v (by simp) n12426_0_0t9
private theorem n12426_0_0j4 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12426_valid endpointValue12427_valid endpointPass12426_4
private theorem n12426_0_0j10 : SpanFeatureComponent (atomOwner ⟨12426,by decide⟩) 141 (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) (⟨62507413,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12426_valid endpointValue12427_valid endpointPass12426_10
theorem atomReplay12426 : Numerics.SpanFeatureBounds (atomOwner ⟨12426,by decide⟩) (atomSpan ⟨12426,by decide⟩) (atomLeft ⟨12426,by decide⟩) (atomRight ⟨12426,by decide⟩) := by
  have hs : atomSpan ⟨12426,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12426,by decide⟩ = (⟨4000372109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12426,by decide⟩ = (⟨62507413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12426_0_0j0
  · exact n12426_0_0j1
  · exact n12426_0_0j2
  · exact n12426_0_0j3
  · exact n12426_0_0j4
  · exact n12426_0_0j5
  · exact n12426_0_0j6
  · exact n12426_0_0j7
  · exact n12426_0_0j8
  · exact n12426_0_0j9
  · exact n12426_0_0j10
private theorem n12427_0_0j0 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t0
private theorem n12427_0_0j1 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t1
private theorem n12427_0_0j2 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t2
private theorem n12427_0_0j3 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t3
private theorem n12427_0_0j5 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t5
private theorem n12427_0_0j6 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12427_0_0v (fun _ => activeSpan141) n12427_0_0t6
private theorem n12427_0_0j7 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t7
private theorem n12427_0_0j8 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t8
private theorem n12427_0_0j9 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12427_0_0v (by simp) n12427_0_0t9
private theorem n12427_0_0j4 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12427_valid endpointValue12428_valid endpointPass12427_4
private theorem n12427_0_0j10 : SpanFeatureComponent (atomOwner ⟨12427,by decide⟩) 141 (⟨62507413,88473600,by decide,by decide⟩ : ℚ) (⟨148169521,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12427_valid endpointValue12428_valid endpointPass12427_10
theorem atomReplay12427 : Numerics.SpanFeatureBounds (atomOwner ⟨12427,by decide⟩) (atomSpan ⟨12427,by decide⟩) (atomLeft ⟨12427,by decide⟩) (atomRight ⟨12427,by decide⟩) := by
  have hs : atomSpan ⟨12427,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12427,by decide⟩ = (⟨62507413,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12427,by decide⟩ = (⟨148169521,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12427_0_0j0
  · exact n12427_0_0j1
  · exact n12427_0_0j2
  · exact n12427_0_0j3
  · exact n12427_0_0j4
  · exact n12427_0_0j5
  · exact n12427_0_0j6
  · exact n12427_0_0j7
  · exact n12427_0_0j8
  · exact n12427_0_0j9
  · exact n12427_0_0j10
private theorem n12428_0_0j0 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t0
private theorem n12428_0_0j1 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t1
private theorem n12428_0_0j2 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t2
private theorem n12428_0_0j3 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t3
private theorem n12428_0_0j5 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t5
private theorem n12428_0_0j6 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12428_0_0v (fun _ => activeSpan141) n12428_0_0t6
private theorem n12428_0_0j7 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t7
private theorem n12428_0_0j8 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t8
private theorem n12428_0_0j9 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12428_0_0v (by simp) n12428_0_0t9
private theorem n12428_0_0j4 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12428_valid endpointValue12429_valid endpointPass12428_4
private theorem n12428_0_0j10 : SpanFeatureComponent (atomOwner ⟨12428,by decide⟩) 141 (⟨148169521,209715200,by decide,by decide⟩ : ℚ) (⟨500085001,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12428_valid endpointValue12429_valid endpointPass12428_10
theorem atomReplay12428 : Numerics.SpanFeatureBounds (atomOwner ⟨12428,by decide⟩) (atomSpan ⟨12428,by decide⟩) (atomLeft ⟨12428,by decide⟩) (atomRight ⟨12428,by decide⟩) := by
  have hs : atomSpan ⟨12428,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12428,by decide⟩ = (⟨148169521,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12428,by decide⟩ = (⟨500085001,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12428_0_0j0
  · exact n12428_0_0j1
  · exact n12428_0_0j2
  · exact n12428_0_0j3
  · exact n12428_0_0j4
  · exact n12428_0_0j5
  · exact n12428_0_0j6
  · exact n12428_0_0j7
  · exact n12428_0_0j8
  · exact n12428_0_0j9
  · exact n12428_0_0j10
private theorem n12429_0_0j0 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t0
private theorem n12429_0_0j1 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t1
private theorem n12429_0_0j2 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t2
private theorem n12429_0_0j3 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t3
private theorem n12429_0_0j5 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t5
private theorem n12429_0_0j6 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12429_0_0v (fun _ => activeSpan141) n12429_0_0t6
private theorem n12429_0_0j7 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t7
private theorem n12429_0_0j8 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t8
private theorem n12429_0_0j9 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12429_0_0v (by simp) n12429_0_0t9
private theorem n12429_0_0j4 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12429_valid endpointValue12430_valid endpointPass12429_4
private theorem n12429_0_0j10 : SpanFeatureComponent (atomOwner ⟨12429,by decide⟩) 141 (⟨500085001,707788800,by decide,by decide⟩ : ℚ) (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12429_valid endpointValue12430_valid endpointPass12429_10
theorem atomReplay12429 : Numerics.SpanFeatureBounds (atomOwner ⟨12429,by decide⟩) (atomSpan ⟨12429,by decide⟩) (atomLeft ⟨12429,by decide⟩) (atomRight ⟨12429,by decide⟩) := by
  have hs : atomSpan ⟨12429,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12429,by decide⟩ = (⟨500085001,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12429,by decide⟩ = (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12429_0_0j0
  · exact n12429_0_0j1
  · exact n12429_0_0j2
  · exact n12429_0_0j3
  · exact n12429_0_0j4
  · exact n12429_0_0j5
  · exact n12429_0_0j6
  · exact n12429_0_0j7
  · exact n12429_0_0j8
  · exact n12429_0_0j9
  · exact n12429_0_0j10
private theorem n12430_0_0j0 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t0
private theorem n12430_0_0j1 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t1
private theorem n12430_0_0j2 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t2
private theorem n12430_0_0j3 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t3
private theorem n12430_0_0j5 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t5
private theorem n12430_0_0j6 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12430_0_0v (fun _ => activeSpan141) n12430_0_0t6
private theorem n12430_0_0j7 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t7
private theorem n12430_0_0j8 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t8
private theorem n12430_0_0j9 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12430_0_0v (by simp) n12430_0_0t9
private theorem n12430_0_0j4 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12430_valid endpointValue12431_valid endpointPass12430_4
private theorem n12430_0_0j10 : SpanFeatureComponent (atomOwner ⟨12430,by decide⟩) 141 (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) (⟨36177,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12430_valid endpointValue12431_valid endpointPass12430_10
theorem atomReplay12430 : Numerics.SpanFeatureBounds (atomOwner ⟨12430,by decide⟩) (atomSpan ⟨12430,by decide⟩) (atomLeft ⟨12430,by decide⟩) (atomRight ⟨12430,by decide⟩) := by
  have hs : atomSpan ⟨12430,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12430,by decide⟩ = (⟨4000783249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12430,by decide⟩ = (⟨36177,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12430_0_0j0
  · exact n12430_0_0j1
  · exact n12430_0_0j2
  · exact n12430_0_0j3
  · exact n12430_0_0j4
  · exact n12430_0_0j5
  · exact n12430_0_0j6
  · exact n12430_0_0j7
  · exact n12430_0_0j8
  · exact n12430_0_0j9
  · exact n12430_0_0j10
private theorem n12431_0_0j0 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t0
private theorem n12431_0_0j1 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t1
private theorem n12431_0_0j2 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t2
private theorem n12431_0_0j3 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t3
private theorem n12431_0_0j5 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t5
private theorem n12431_0_0j6 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12431_0_0v (fun _ => activeSpan141) n12431_0_0t6
private theorem n12431_0_0j7 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t7
private theorem n12431_0_0j8 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t8
private theorem n12431_0_0j9 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12431_0_0v (by simp) n12431_0_0t9
private theorem n12431_0_0j4 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12431_valid endpointValue12432_valid endpointPass12431_4
private theorem n12431_0_0j10 : SpanFeatureComponent (atomOwner ⟨12431,by decide⟩) 141 (⟨36177,51200,by decide,by decide⟩ : ℚ) (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12431_valid endpointValue12432_valid endpointPass12431_10
theorem atomReplay12431 : Numerics.SpanFeatureBounds (atomOwner ⟨12431,by decide⟩) (atomSpan ⟨12431,by decide⟩) (atomLeft ⟨12431,by decide⟩) (atomRight ⟨12431,by decide⟩) := by
  have hs : atomSpan ⟨12431,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12431,by decide⟩ = (⟨36177,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12431,by decide⟩ = (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12431_0_0j0
  · exact n12431_0_0j1
  · exact n12431_0_0j2
  · exact n12431_0_0j3
  · exact n12431_0_0j4
  · exact n12431_0_0j5
  · exact n12431_0_0j6
  · exact n12431_0_0j7
  · exact n12431_0_0j8
  · exact n12431_0_0j9
  · exact n12431_0_0j10
private theorem n12432_0_0j0 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t0
private theorem n12432_0_0j1 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t1
private theorem n12432_0_0j2 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t2
private theorem n12432_0_0j3 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t3
private theorem n12432_0_0j5 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t5
private theorem n12432_0_0j6 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12432_0_0v (fun _ => activeSpan141) n12432_0_0t6
private theorem n12432_0_0j7 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t7
private theorem n12432_0_0j8 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t8
private theorem n12432_0_0j9 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12432_0_0v (by simp) n12432_0_0t9
private theorem n12432_0_0j4 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12432_valid endpointValue12433_valid endpointPass12432_4
private theorem n12432_0_0j10 : SpanFeatureComponent (atomOwner ⟨12432,by decide⟩) 141 (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) (⟨500136839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12432_valid endpointValue12433_valid endpointPass12432_10
theorem atomReplay12432 : Numerics.SpanFeatureBounds (atomOwner ⟨12432,by decide⟩) (atomSpan ⟨12432,by decide⟩) (atomLeft ⟨12432,by decide⟩) (atomRight ⟨12432,by decide⟩) := by
  have hs : atomSpan ⟨12432,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12432,by decide⟩ = (⟨4000990607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12432,by decide⟩ = (⟨500136839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12432_0_0j0
  · exact n12432_0_0j1
  · exact n12432_0_0j2
  · exact n12432_0_0j3
  · exact n12432_0_0j4
  · exact n12432_0_0j5
  · exact n12432_0_0j6
  · exact n12432_0_0j7
  · exact n12432_0_0j8
  · exact n12432_0_0j9
  · exact n12432_0_0j10
private theorem n12433_0_0j0 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t0
private theorem n12433_0_0j1 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t1
private theorem n12433_0_0j2 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t2
private theorem n12433_0_0j3 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t3
private theorem n12433_0_0j5 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t5
private theorem n12433_0_0j6 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12433_0_0v (fun _ => activeSpan141) n12433_0_0t6
private theorem n12433_0_0j7 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t7
private theorem n12433_0_0j8 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t8
private theorem n12433_0_0j9 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12433_0_0v (by simp) n12433_0_0t9
private theorem n12433_0_0j4 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12433_valid endpointValue12434_valid endpointPass12433_4
private theorem n12433_0_0j10 : SpanFeatureComponent (atomOwner ⟨12433,by decide⟩) 141 (⟨500136839,707788800,by decide,by decide⟩ : ℚ) (⟨148192559,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12433_valid endpointValue12434_valid endpointPass12433_10
theorem atomReplay12433 : Numerics.SpanFeatureBounds (atomOwner ⟨12433,by decide⟩) (atomSpan ⟨12433,by decide⟩) (atomLeft ⟨12433,by decide⟩) (atomRight ⟨12433,by decide⟩) := by
  have hs : atomSpan ⟨12433,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12433,by decide⟩ = (⟨500136839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12433,by decide⟩ = (⟨148192559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12433_0_0j0
  · exact n12433_0_0j1
  · exact n12433_0_0j2
  · exact n12433_0_0j3
  · exact n12433_0_0j4
  · exact n12433_0_0j5
  · exact n12433_0_0j6
  · exact n12433_0_0j7
  · exact n12433_0_0j8
  · exact n12433_0_0j9
  · exact n12433_0_0j10
private theorem n12434_0_0j0 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t0
private theorem n12434_0_0j1 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t1
private theorem n12434_0_0j2 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t2
private theorem n12434_0_0j3 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t3
private theorem n12434_0_0j5 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t5
private theorem n12434_0_0j6 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12434_0_0v (fun _ => activeSpan141) n12434_0_0t6
private theorem n12434_0_0j7 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t7
private theorem n12434_0_0j8 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t8
private theorem n12434_0_0j9 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12434_0_0v (by simp) n12434_0_0t9
private theorem n12434_0_0j4 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12434_valid endpointValue12435_valid endpointPass12434_4
private theorem n12434_0_0j10 : SpanFeatureComponent (atomOwner ⟨12434,by decide⟩) 141 (⟨148192559,209715200,by decide,by decide⟩ : ℚ) (⟨62520371,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12434_valid endpointValue12435_valid endpointPass12434_10
theorem atomReplay12434 : Numerics.SpanFeatureBounds (atomOwner ⟨12434,by decide⟩) (atomSpan ⟨12434,by decide⟩) (atomLeft ⟨12434,by decide⟩) (atomRight ⟨12434,by decide⟩) := by
  have hs : atomSpan ⟨12434,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12434,by decide⟩ = (⟨148192559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12434,by decide⟩ = (⟨62520371,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12434_0_0j0
  · exact n12434_0_0j1
  · exact n12434_0_0j2
  · exact n12434_0_0j3
  · exact n12434_0_0j4
  · exact n12434_0_0j5
  · exact n12434_0_0j6
  · exact n12434_0_0j7
  · exact n12434_0_0j8
  · exact n12434_0_0j9
  · exact n12434_0_0j10
private theorem n12435_0_0j0 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t0
private theorem n12435_0_0j1 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t1
private theorem n12435_0_0j2 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t2
private theorem n12435_0_0j3 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t3
private theorem n12435_0_0j5 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t5
private theorem n12435_0_0j6 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12435_0_0v (fun _ => activeSpan141) n12435_0_0t6
private theorem n12435_0_0j7 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t7
private theorem n12435_0_0j8 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t8
private theorem n12435_0_0j9 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12435_0_0v (by simp) n12435_0_0t9
private theorem n12435_0_0j4 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12435_valid endpointValue12436_valid endpointPass12435_4
private theorem n12435_0_0j10 : SpanFeatureComponent (atomOwner ⟨12435,by decide⟩) 141 (⟨62520371,88473600,by decide,by decide⟩ : ℚ) (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12435_valid endpointValue12436_valid endpointPass12435_10
theorem atomReplay12435 : Numerics.SpanFeatureBounds (atomOwner ⟨12435,by decide⟩) (atomSpan ⟨12435,by decide⟩) (atomLeft ⟨12435,by decide⟩) (atomRight ⟨12435,by decide⟩) := by
  have hs : atomSpan ⟨12435,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12435,by decide⟩ = (⟨62520371,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12435,by decide⟩ = (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12435_0_0j0
  · exact n12435_0_0j1
  · exact n12435_0_0j2
  · exact n12435_0_0j3
  · exact n12435_0_0j4
  · exact n12435_0_0j5
  · exact n12435_0_0j6
  · exact n12435_0_0j7
  · exact n12435_0_0j8
  · exact n12435_0_0j9
  · exact n12435_0_0j10
private theorem n12436_0_0j0 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t0
private theorem n12436_0_0j1 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t1
private theorem n12436_0_0j2 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t2
private theorem n12436_0_0j3 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t3
private theorem n12436_0_0j5 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t5
private theorem n12436_0_0j6 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12436_0_0v (fun _ => activeSpan141) n12436_0_0t6
private theorem n12436_0_0j7 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t7
private theorem n12436_0_0j8 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t8
private theorem n12436_0_0j9 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12436_0_0v (by simp) n12436_0_0t9
private theorem n12436_0_0j4 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12436_valid endpointValue12437_valid endpointPass12436_4
private theorem n12436_0_0j10 : SpanFeatureComponent (atomOwner ⟨12436,by decide⟩) 141 (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) (⟨18525527,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12436_valid endpointValue12437_valid endpointPass12436_10
theorem atomReplay12436 : Numerics.SpanFeatureBounds (atomOwner ⟨12436,by decide⟩) (atomSpan ⟨12436,by decide⟩) (atomLeft ⟨12436,by decide⟩) (atomRight ⟨12436,by decide⟩) := by
  have hs : atomSpan ⟨12436,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12436,by decide⟩ = (⟨4001408659,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12436,by decide⟩ = (⟨18525527,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12436_0_0j0
  · exact n12436_0_0j1
  · exact n12436_0_0j2
  · exact n12436_0_0j3
  · exact n12436_0_0j4
  · exact n12436_0_0j5
  · exact n12436_0_0j6
  · exact n12436_0_0j7
  · exact n12436_0_0j8
  · exact n12436_0_0j9
  · exact n12436_0_0j10
private theorem n12437_0_0j0 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t0
private theorem n12437_0_0j1 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t1
private theorem n12437_0_0j2 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t2
private theorem n12437_0_0j3 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t3
private theorem n12437_0_0j5 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t5
private theorem n12437_0_0j6 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12437_0_0v (fun _ => activeSpan141) n12437_0_0t6
private theorem n12437_0_0j7 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t7
private theorem n12437_0_0j8 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t8
private theorem n12437_0_0j9 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12437_0_0v (by simp) n12437_0_0t9
private theorem n12437_0_0j4 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12437_valid endpointValue12438_valid endpointPass12437_4
private theorem n12437_0_0j10 : SpanFeatureComponent (atomOwner ⟨12437,by decide⟩) 141 (⟨18525527,26214400,by decide,by decide⟩ : ℚ) (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12437_valid endpointValue12438_valid endpointPass12437_10
theorem atomReplay12437 : Numerics.SpanFeatureBounds (atomOwner ⟨12437,by decide⟩) (atomSpan ⟨12437,by decide⟩) (atomLeft ⟨12437,by decide⟩) (atomRight ⟨12437,by decide⟩) := by
  have hs : atomSpan ⟨12437,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12437,by decide⟩ = (⟨18525527,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12437,by decide⟩ = (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12437_0_0j0
  · exact n12437_0_0j1
  · exact n12437_0_0j2
  · exact n12437_0_0j3
  · exact n12437_0_0j4
  · exact n12437_0_0j5
  · exact n12437_0_0j6
  · exact n12437_0_0j7
  · exact n12437_0_0j8
  · exact n12437_0_0j9
  · exact n12437_0_0j10
private theorem n12438_0_0j0 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t0
private theorem n12438_0_0j1 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t1
private theorem n12438_0_0j2 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t2
private theorem n12438_0_0j3 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t3
private theorem n12438_0_0j5 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t5
private theorem n12438_0_0j6 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12438_0_0v (fun _ => activeSpan141) n12438_0_0t6
private theorem n12438_0_0j7 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t7
private theorem n12438_0_0j8 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t8
private theorem n12438_0_0j9 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12438_0_0v (by simp) n12438_0_0t9
private theorem n12438_0_0j4 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12438_valid endpointValue12439_valid endpointPass12438_4
private theorem n12438_0_0j10 : SpanFeatureComponent (atomOwner ⟨12438,by decide⟩) 141 (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) (⟨7815869,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12438_valid endpointValue12439_valid endpointPass12438_10
theorem atomReplay12438 : Numerics.SpanFeatureBounds (atomOwner ⟨12438,by decide⟩) (atomSpan ⟨12438,by decide⟩) (atomLeft ⟨12438,by decide⟩) (atomRight ⟨12438,by decide⟩) := by
  have hs : atomSpan ⟨12438,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12438,by decide⟩ = (⟨4001619257,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12438,by decide⟩ = (⟨7815869,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12438_0_0j0
  · exact n12438_0_0j1
  · exact n12438_0_0j2
  · exact n12438_0_0j3
  · exact n12438_0_0j4
  · exact n12438_0_0j5
  · exact n12438_0_0j6
  · exact n12438_0_0j7
  · exact n12438_0_0j8
  · exact n12438_0_0j9
  · exact n12438_0_0j10
private theorem n12439_0_0j0 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t0
private theorem n12439_0_0j1 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t1
private theorem n12439_0_0j2 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t2
private theorem n12439_0_0j3 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t3
private theorem n12439_0_0j5 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t5
private theorem n12439_0_0j6 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12439_0_0v (fun _ => activeSpan141) n12439_0_0t6
private theorem n12439_0_0j7 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t7
private theorem n12439_0_0j8 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t8
private theorem n12439_0_0j9 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12439_0_0v (by simp) n12439_0_0t9
private theorem n12439_0_0j4 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12439_valid endpointValue12440_valid endpointPass12439_4
private theorem n12439_0_0j10 : SpanFeatureComponent (atomOwner ⟨12439,by decide⟩) 141 (⟨7815869,11059200,by decide,by decide⟩ : ℚ) (⟨148215957,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12439_valid endpointValue12440_valid endpointPass12439_10
theorem atomReplay12439 : Numerics.SpanFeatureBounds (atomOwner ⟨12439,by decide⟩) (atomSpan ⟨12439,by decide⟩) (atomLeft ⟨12439,by decide⟩) (atomRight ⟨12439,by decide⟩) := by
  have hs : atomSpan ⟨12439,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12439,by decide⟩ = (⟨7815869,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12439,by decide⟩ = (⟨148215957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12439_0_0j0
  · exact n12439_0_0j1
  · exact n12439_0_0j2
  · exact n12439_0_0j3
  · exact n12439_0_0j4
  · exact n12439_0_0j5
  · exact n12439_0_0j6
  · exact n12439_0_0j7
  · exact n12439_0_0j8
  · exact n12439_0_0j9
  · exact n12439_0_0j10
private theorem n12440_0_0j0 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t0
private theorem n12440_0_0j1 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t1
private theorem n12440_0_0j2 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t2
private theorem n12440_0_0j3 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t3
private theorem n12440_0_0j5 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t5
private theorem n12440_0_0j6 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12440_0_0v (fun _ => activeSpan141) n12440_0_0t6
private theorem n12440_0_0j7 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t7
private theorem n12440_0_0j8 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t8
private theorem n12440_0_0j9 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12440_0_0v (by simp) n12440_0_0t9
private theorem n12440_0_0j4 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12440_valid endpointValue12441_valid endpointPass12440_4
private theorem n12440_0_0j10 : SpanFeatureComponent (atomOwner ⟨12440,by decide⟩) 141 (⟨148215957,209715200,by decide,by decide⟩ : ℚ) (⟨500242123,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12440_valid endpointValue12441_valid endpointPass12440_10
theorem atomReplay12440 : Numerics.SpanFeatureBounds (atomOwner ⟨12440,by decide⟩) (atomSpan ⟨12440,by decide⟩) (atomLeft ⟨12440,by decide⟩) (atomRight ⟨12440,by decide⟩) := by
  have hs : atomSpan ⟨12440,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12440,by decide⟩ = (⟨148215957,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12440,by decide⟩ = (⟨500242123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12440_0_0j0
  · exact n12440_0_0j1
  · exact n12440_0_0j2
  · exact n12440_0_0j3
  · exact n12440_0_0j4
  · exact n12440_0_0j5
  · exact n12440_0_0j6
  · exact n12440_0_0j7
  · exact n12440_0_0j8
  · exact n12440_0_0j9
  · exact n12440_0_0j10
private theorem n12441_0_0j0 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t0
private theorem n12441_0_0j1 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t1
private theorem n12441_0_0j2 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t2
private theorem n12441_0_0j3 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t3
private theorem n12441_0_0j5 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t5
private theorem n12441_0_0j6 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12441_0_0v (fun _ => activeSpan141) n12441_0_0t6
private theorem n12441_0_0j7 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t7
private theorem n12441_0_0j8 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t8
private theorem n12441_0_0j9 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12441_0_0v (by simp) n12441_0_0t9
private theorem n12441_0_0j4 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12441_valid endpointValue12442_valid endpointPass12441_4
private theorem n12441_0_0j10 : SpanFeatureComponent (atomOwner ⟨12441,by decide⟩) 141 (⟨500242123,707788800,by decide,by decide⟩ : ℚ) (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12441_valid endpointValue12442_valid endpointPass12441_10
theorem atomReplay12441 : Numerics.SpanFeatureBounds (atomOwner ⟨12441,by decide⟩) (atomSpan ⟨12441,by decide⟩) (atomLeft ⟨12441,by decide⟩) (atomRight ⟨12441,by decide⟩) := by
  have hs : atomSpan ⟨12441,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12441,by decide⟩ = (⟨500242123,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12441,by decide⟩ = (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12441_0_0j0
  · exact n12441_0_0j1
  · exact n12441_0_0j2
  · exact n12441_0_0j3
  · exact n12441_0_0j4
  · exact n12441_0_0j5
  · exact n12441_0_0j6
  · exact n12441_0_0j7
  · exact n12441_0_0j8
  · exact n12441_0_0j9
  · exact n12441_0_0j10
private theorem n12442_0_0j0 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t0
private theorem n12442_0_0j1 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t1
private theorem n12442_0_0j2 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t2
private theorem n12442_0_0j3 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t3
private theorem n12442_0_0j5 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t5
private theorem n12442_0_0j6 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12442_0_0v (fun _ => activeSpan141) n12442_0_0t6
private theorem n12442_0_0j7 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t7
private theorem n12442_0_0j8 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t8
private theorem n12442_0_0j9 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12442_0_0v (by simp) n12442_0_0t9
private theorem n12442_0_0j4 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12442_valid endpointValue12443_valid endpointPass12442_4
private theorem n12442_0_0j10 : SpanFeatureComponent (atomOwner ⟨12442,by decide⟩) 141 (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) (⟨2316059,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12442_valid endpointValue12443_valid endpointPass12442_10
theorem atomReplay12442 : Numerics.SpanFeatureBounds (atomOwner ⟨12442,by decide⟩) (atomSpan ⟨12442,by decide⟩) (atomLeft ⟨12442,by decide⟩) (atomRight ⟨12442,by decide⟩) := by
  have hs : atomSpan ⟨12442,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12442,by decide⟩ = (⟨4002043357,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12442,by decide⟩ = (⟨2316059,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12442_0_0j0
  · exact n12442_0_0j1
  · exact n12442_0_0j2
  · exact n12442_0_0j3
  · exact n12442_0_0j4
  · exact n12442_0_0j5
  · exact n12442_0_0j6
  · exact n12442_0_0j7
  · exact n12442_0_0j8
  · exact n12442_0_0j9
  · exact n12442_0_0j10
private theorem n12443_0_0j0 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t0
private theorem n12443_0_0j1 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t1
private theorem n12443_0_0j2 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t2
private theorem n12443_0_0j3 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t3
private theorem n12443_0_0j5 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t5
private theorem n12443_0_0j6 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12443_0_0v (fun _ => activeSpan141) n12443_0_0t6
private theorem n12443_0_0j7 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t7
private theorem n12443_0_0j8 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t8
private theorem n12443_0_0j9 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12443_0_0v (by simp) n12443_0_0t9
private theorem n12443_0_0j4 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12443_valid endpointValue12444_valid endpointPass12443_4
private theorem n12443_0_0j10 : SpanFeatureComponent (atomOwner ⟨12443,by decide⟩) 141 (⟨2316059,3276800,by decide,by decide⟩ : ℚ) (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12443_valid endpointValue12444_valid endpointPass12443_10
theorem atomReplay12443 : Numerics.SpanFeatureBounds (atomOwner ⟨12443,by decide⟩) (atomSpan ⟨12443,by decide⟩) (atomLeft ⟨12443,by decide⟩) (atomRight ⟨12443,by decide⟩) := by
  have hs : atomSpan ⟨12443,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12443,by decide⟩ = (⟨2316059,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12443,by decide⟩ = (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12443_0_0j0
  · exact n12443_0_0j1
  · exact n12443_0_0j2
  · exact n12443_0_0j3
  · exact n12443_0_0j4
  · exact n12443_0_0j5
  · exact n12443_0_0j6
  · exact n12443_0_0j7
  · exact n12443_0_0j8
  · exact n12443_0_0j9
  · exact n12443_0_0j10
private theorem n12444_0_0j0 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t0
private theorem n12444_0_0j1 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t1
private theorem n12444_0_0j2 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t2
private theorem n12444_0_0j3 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t3
private theorem n12444_0_0j5 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t5
private theorem n12444_0_0j6 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12444_0_0v (fun _ => activeSpan141) n12444_0_0t6
private theorem n12444_0_0j7 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t7
private theorem n12444_0_0j8 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t8
private theorem n12444_0_0j9 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12444_0_0v (by simp) n12444_0_0t9
private theorem n12444_0_0j4 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12444_valid endpointValue12445_valid endpointPass12444_4
private theorem n12444_0_0j10 : SpanFeatureComponent (atomOwner ⟨12444,by decide⟩) 141 (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) (⟨500295473,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12444_valid endpointValue12445_valid endpointPass12444_10
theorem atomReplay12444 : Numerics.SpanFeatureBounds (atomOwner ⟨12444,by decide⟩) (atomSpan ⟨12444,by decide⟩) (atomLeft ⟨12444,by decide⟩) (atomRight ⟨12444,by decide⟩) := by
  have hs : atomSpan ⟨12444,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12444,by decide⟩ = (⟨4002256763,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12444,by decide⟩ = (⟨500295473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12444_0_0j0
  · exact n12444_0_0j1
  · exact n12444_0_0j2
  · exact n12444_0_0j3
  · exact n12444_0_0j4
  · exact n12444_0_0j5
  · exact n12444_0_0j6
  · exact n12444_0_0j7
  · exact n12444_0_0j8
  · exact n12444_0_0j9
  · exact n12444_0_0j10
private theorem n12445_0_0j0 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t0
private theorem n12445_0_0j1 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t1
private theorem n12445_0_0j2 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t2
private theorem n12445_0_0j3 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t3
private theorem n12445_0_0j5 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t5
private theorem n12445_0_0j6 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12445_0_0v (fun _ => activeSpan141) n12445_0_0t6
private theorem n12445_0_0j7 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t7
private theorem n12445_0_0j8 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t8
private theorem n12445_0_0j9 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12445_0_0v (by simp) n12445_0_0t9
private theorem n12445_0_0j4 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12445_valid endpointValue12446_valid endpointPass12445_4
private theorem n12445_0_0j10 : SpanFeatureComponent (atomOwner ⟨12445,by decide⟩) 141 (⟨500295473,707788800,by decide,by decide⟩ : ℚ) (⟨148239667,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12445_valid endpointValue12446_valid endpointPass12445_10
theorem atomReplay12445 : Numerics.SpanFeatureBounds (atomOwner ⟨12445,by decide⟩) (atomSpan ⟨12445,by decide⟩) (atomLeft ⟨12445,by decide⟩) (atomRight ⟨12445,by decide⟩) := by
  have hs : atomSpan ⟨12445,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12445,by decide⟩ = (⟨500295473,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12445,by decide⟩ = (⟨148239667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12445_0_0j0
  · exact n12445_0_0j1
  · exact n12445_0_0j2
  · exact n12445_0_0j3
  · exact n12445_0_0j4
  · exact n12445_0_0j5
  · exact n12445_0_0j6
  · exact n12445_0_0j7
  · exact n12445_0_0j8
  · exact n12445_0_0j9
  · exact n12445_0_0j10
private theorem n12446_0_0j0 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t0
private theorem n12446_0_0j1 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t1
private theorem n12446_0_0j2 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t2
private theorem n12446_0_0j3 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t3
private theorem n12446_0_0j5 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t5
private theorem n12446_0_0j6 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12446_0_0v (fun _ => activeSpan141) n12446_0_0t6
private theorem n12446_0_0j7 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t7
private theorem n12446_0_0j8 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t8
private theorem n12446_0_0j9 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12446_0_0v (by simp) n12446_0_0t9
private theorem n12446_0_0j4 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12446_valid endpointValue12447_valid endpointPass12446_4
private theorem n12446_0_0j10 : SpanFeatureComponent (atomOwner ⟨12446,by decide⟩) 141 (⟨148239667,209715200,by decide,by decide⟩ : ℚ) (⟨122149,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12446_valid endpointValue12447_valid endpointPass12446_10
theorem atomReplay12446 : Numerics.SpanFeatureBounds (atomOwner ⟨12446,by decide⟩) (atomSpan ⟨12446,by decide⟩) (atomLeft ⟨12446,by decide⟩) (atomRight ⟨12446,by decide⟩) := by
  have hs : atomSpan ⟨12446,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12446,by decide⟩ = (⟨148239667,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12446,by decide⟩ = (⟨122149,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12446_0_0j0
  · exact n12446_0_0j1
  · exact n12446_0_0j2
  · exact n12446_0_0j3
  · exact n12446_0_0j4
  · exact n12446_0_0j5
  · exact n12446_0_0j6
  · exact n12446_0_0j7
  · exact n12446_0_0j8
  · exact n12446_0_0j9
  · exact n12446_0_0j10
private theorem n12447_0_0j0 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t0
private theorem n12447_0_0j1 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t1
private theorem n12447_0_0j2 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t2
private theorem n12447_0_0j3 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t3
private theorem n12447_0_0j5 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t5
private theorem n12447_0_0j6 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes141) n12447_0_0v (fun _ => activeSpan141) n12447_0_0t6
private theorem n12447_0_0j7 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t7
private theorem n12447_0_0j8 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t8
private theorem n12447_0_0j9 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12447_0_0v (by simp) n12447_0_0t9
private theorem n12447_0_0j4 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion156.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue12447_valid endpointValue12448_valid endpointPass12447_4
private theorem n12447_0_0j10 : SpanFeatureComponent (atomOwner ⟨12447,by decide⟩) 141 (⟨122149,172800,by decide,by decide⟩ : ℚ) (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion309.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue12447_valid endpointValue12448_valid endpointPass12447_10
theorem atomReplay12447 : Numerics.SpanFeatureBounds (atomOwner ⟨12447,by decide⟩) (atomSpan ⟨12447,by decide⟩) (atomLeft ⟨12447,by decide⟩) (atomRight ⟨12447,by decide⟩) := by
  have hs : atomSpan ⟨12447,by decide⟩ = 141 := by decide +kernel
  have hl : atomLeft ⟨12447,by decide⟩ = (⟨122149,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12447,by decide⟩ = (⟨4002686047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12447_0_0j0
  · exact n12447_0_0j1
  · exact n12447_0_0j2
  · exact n12447_0_0j3
  · exact n12447_0_0j4
  · exact n12447_0_0j5
  · exact n12447_0_0j6
  · exact n12447_0_0j7
  · exact n12447_0_0j8
  · exact n12447_0_0j9
  · exact n12447_0_0j10

theorem replayPart388 : CoversIndices AtomReplayed 12416 12448 := by
  refine coversIndices_of_fin (P := AtomReplayed) 12416 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay12416
  · intro h
    exact atomReplay12417
  · intro h
    exact atomReplay12418
  · intro h
    exact atomReplay12419
  · intro h
    exact atomReplay12420
  · intro h
    exact atomReplay12421
  · intro h
    exact atomReplay12422
  · intro h
    exact atomReplay12423
  · intro h
    exact atomReplay12424
  · intro h
    exact atomReplay12425
  · intro h
    exact atomReplay12426
  · intro h
    exact atomReplay12427
  · intro h
    exact atomReplay12428
  · intro h
    exact atomReplay12429
  · intro h
    exact atomReplay12430
  · intro h
    exact atomReplay12431
  · intro h
    exact atomReplay12432
  · intro h
    exact atomReplay12433
  · intro h
    exact atomReplay12434
  · intro h
    exact atomReplay12435
  · intro h
    exact atomReplay12436
  · intro h
    exact atomReplay12437
  · intro h
    exact atomReplay12438
  · intro h
    exact atomReplay12439
  · intro h
    exact atomReplay12440
  · intro h
    exact atomReplay12441
  · intro h
    exact atomReplay12442
  · intro h
    exact atomReplay12443
  · intro h
    exact atomReplay12444
  · intro h
    exact atomReplay12445
  · intro h
    exact atomReplay12446
  · intro h
    exact atomReplay12447
end Frankl.CertificateFeature
