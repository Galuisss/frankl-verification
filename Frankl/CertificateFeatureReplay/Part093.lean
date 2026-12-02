import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part093
import Frankl.CertificateFeatureReplay.Part091
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2976_0_0j0 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t0
private theorem n2976_0_0j1 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t1
private theorem n2976_0_0j2 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t2
private theorem n2976_0_0j3 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t3
private theorem n2976_0_0j5 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t5
private theorem n2976_0_0j6 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2976_0_0v (fun _ => activeSpan124) n2976_0_0t6
private theorem n2976_0_0j7 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t7
private theorem n2976_0_0j8 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t8
private theorem n2976_0_0j9 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2976_0_0v (by simp) n2976_0_0t9
private theorem n2976_0_0j4 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2976_valid endpointValue2977_valid endpointPass2976_4
private theorem n2976_0_0j10 : SpanFeatureComponent (atomOwner ⟨2976,by decide⟩) 124 (⟨141531251,226492416,by decide,by decide⟩ : ℚ) (⟨442289681,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2976_valid endpointValue2977_valid endpointPass2976_10
theorem atomReplay2976 : Numerics.SpanFeatureBounds (atomOwner ⟨2976,by decide⟩) (atomSpan ⟨2976,by decide⟩) (atomLeft ⟨2976,by decide⟩) (atomRight ⟨2976,by decide⟩) := by
  have hs : atomSpan ⟨2976,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2976,by decide⟩ = (⟨141531251,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2976,by decide⟩ = (⟨442289681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2976_0_0j0
  · exact n2976_0_0j1
  · exact n2976_0_0j2
  · exact n2976_0_0j3
  · exact n2976_0_0j4
  · exact n2976_0_0j5
  · exact n2976_0_0j6
  · exact n2976_0_0j7
  · exact n2976_0_0j8
  · exact n2976_0_0j9
  · exact n2976_0_0j10
private theorem n2977_0_0j0 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t0
private theorem n2977_0_0j1 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t1
private theorem n2977_0_0j2 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t2
private theorem n2977_0_0j3 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t3
private theorem n2977_0_0j5 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t5
private theorem n2977_0_0j6 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2977_0_0v (fun _ => activeSpan124) n2977_0_0t6
private theorem n2977_0_0j7 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t7
private theorem n2977_0_0j8 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t8
private theorem n2977_0_0j9 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2977_0_0v (by simp) n2977_0_0t9
private theorem n2977_0_0j4 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2977_valid endpointValue2978_valid endpointPass2977_4
private theorem n2977_0_0j10 : SpanFeatureComponent (atomOwner ⟨2977,by decide⟩) 124 (⟨442289681,707788800,by decide,by decide⟩ : ℚ) (⟨131050099,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2977_valid endpointValue2978_valid endpointPass2977_10
theorem atomReplay2977 : Numerics.SpanFeatureBounds (atomOwner ⟨2977,by decide⟩) (atomSpan ⟨2977,by decide⟩) (atomLeft ⟨2977,by decide⟩) (atomRight ⟨2977,by decide⟩) := by
  have hs : atomSpan ⟨2977,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2977,by decide⟩ = (⟨442289681,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2977,by decide⟩ = (⟨131050099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2977_0_0j0
  · exact n2977_0_0j1
  · exact n2977_0_0j2
  · exact n2977_0_0j3
  · exact n2977_0_0j4
  · exact n2977_0_0j5
  · exact n2977_0_0j6
  · exact n2977_0_0j7
  · exact n2977_0_0j8
  · exact n2977_0_0j9
  · exact n2977_0_0j10
private theorem n2978_0_0j0 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t0
private theorem n2978_0_0j1 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t1
private theorem n2978_0_0j2 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t2
private theorem n2978_0_0j3 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t3
private theorem n2978_0_0j5 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t5
private theorem n2978_0_0j6 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2978_0_0v (fun _ => activeSpan124) n2978_0_0t6
private theorem n2978_0_0j7 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t7
private theorem n2978_0_0j8 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t8
private theorem n2978_0_0j9 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2978_0_0v (by simp) n2978_0_0t9
private theorem n2978_0_0j4 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2978_valid endpointValue2979_valid endpointPass2978_4
private theorem n2978_0_0j10 : SpanFeatureComponent (atomOwner ⟨2978,by decide⟩) 124 (⟨131050099,209715200,by decide,by decide⟩ : ℚ) (⟨107983,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2978_valid endpointValue2979_valid endpointPass2978_10
theorem atomReplay2978 : Numerics.SpanFeatureBounds (atomOwner ⟨2978,by decide⟩) (atomSpan ⟨2978,by decide⟩) (atomLeft ⟨2978,by decide⟩) (atomRight ⟨2978,by decide⟩) := by
  have hs : atomSpan ⟨2978,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2978,by decide⟩ = (⟨131050099,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2978,by decide⟩ = (⟨107983,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2978_0_0j0
  · exact n2978_0_0j1
  · exact n2978_0_0j2
  · exact n2978_0_0j3
  · exact n2978_0_0j4
  · exact n2978_0_0j5
  · exact n2978_0_0j6
  · exact n2978_0_0j7
  · exact n2978_0_0j8
  · exact n2978_0_0j9
  · exact n2978_0_0j10
private theorem n2979_0_0j0 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t0
private theorem n2979_0_0j1 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t1
private theorem n2979_0_0j2 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t2
private theorem n2979_0_0j3 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t3
private theorem n2979_0_0j5 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t5
private theorem n2979_0_0j6 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2979_0_0v (fun _ => activeSpan124) n2979_0_0t6
private theorem n2979_0_0j7 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t7
private theorem n2979_0_0j8 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t8
private theorem n2979_0_0j9 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2979_0_0v (by simp) n2979_0_0t9
private theorem n2979_0_0j4 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2979_valid endpointValue2980_valid endpointPass2979_4
private theorem n2979_0_0j10 : SpanFeatureComponent (atomOwner ⟨2979,by decide⟩) 124 (⟨107983,172800,by decide,by decide⟩ : ℚ) (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2979_valid endpointValue2980_valid endpointPass2979_10
theorem atomReplay2979 : Numerics.SpanFeatureBounds (atomOwner ⟨2979,by decide⟩) (atomSpan ⟨2979,by decide⟩) (atomLeft ⟨2979,by decide⟩) (atomRight ⟨2979,by decide⟩) := by
  have hs : atomSpan ⟨2979,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2979,by decide⟩ = (⟨107983,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2979,by decide⟩ = (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2979_0_0j0
  · exact n2979_0_0j1
  · exact n2979_0_0j2
  · exact n2979_0_0j3
  · exact n2979_0_0j4
  · exact n2979_0_0j5
  · exact n2979_0_0j6
  · exact n2979_0_0j7
  · exact n2979_0_0j8
  · exact n2979_0_0j9
  · exact n2979_0_0j10
private theorem n2980_0_0j0 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t0
private theorem n2980_0_0j1 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t1
private theorem n2980_0_0j2 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t2
private theorem n2980_0_0j3 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t3
private theorem n2980_0_0j5 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t5
private theorem n2980_0_0j6 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2980_0_0v (fun _ => activeSpan124) n2980_0_0t6
private theorem n2980_0_0j7 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t7
private theorem n2980_0_0j8 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t8
private theorem n2980_0_0j9 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2980_0_0v (by simp) n2980_0_0t9
private theorem n2980_0_0j4 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2980_valid endpointValue2981_valid endpointPass2980_4
private theorem n2980_0_0j10 : SpanFeatureComponent (atomOwner ⟨2980,by decide⟩) 124 (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) (⟨655269,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2980_valid endpointValue2981_valid endpointPass2980_10
theorem atomReplay2980 : Numerics.SpanFeatureBounds (atomOwner ⟨2980,by decide⟩) (atomSpan ⟨2980,by decide⟩) (atomLeft ⟨2980,by decide⟩) (atomRight ⟨2980,by decide⟩) := by
  have hs : atomSpan ⟨2980,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2980,by decide⟩ = (⟨707684051,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2980,by decide⟩ = (⟨655269,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2980_0_0j0
  · exact n2980_0_0j1
  · exact n2980_0_0j2
  · exact n2980_0_0j3
  · exact n2980_0_0j4
  · exact n2980_0_0j5
  · exact n2980_0_0j6
  · exact n2980_0_0j7
  · exact n2980_0_0j8
  · exact n2980_0_0j9
  · exact n2980_0_0j10
private theorem n2981_0_0j0 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t0
private theorem n2981_0_0j1 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t1
private theorem n2981_0_0j2 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t2
private theorem n2981_0_0j3 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t3
private theorem n2981_0_0j5 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t5
private theorem n2981_0_0j6 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2981_0_0v (fun _ => activeSpan124) n2981_0_0t6
private theorem n2981_0_0j7 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t7
private theorem n2981_0_0j8 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t8
private theorem n2981_0_0j9 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2981_0_0v (by simp) n2981_0_0t9
private theorem n2981_0_0j4 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2981_valid endpointValue2982_valid endpointPass2981_4
private theorem n2981_0_0j10 : SpanFeatureComponent (atomOwner ⟨2981,by decide⟩) 124 (⟨655269,1048576,by decide,by decide⟩ : ℚ) (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2981_valid endpointValue2982_valid endpointPass2981_10
theorem atomReplay2981 : Numerics.SpanFeatureBounds (atomOwner ⟨2981,by decide⟩) (atomSpan ⟨2981,by decide⟩) (atomLeft ⟨2981,by decide⟩) (atomRight ⟨2981,by decide⟩) := by
  have hs : atomSpan ⟨2981,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2981,by decide⟩ = (⟨655269,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2981,by decide⟩ = (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2981_0_0j0
  · exact n2981_0_0j1
  · exact n2981_0_0j2
  · exact n2981_0_0j3
  · exact n2981_0_0j4
  · exact n2981_0_0j5
  · exact n2981_0_0j6
  · exact n2981_0_0j7
  · exact n2981_0_0j8
  · exact n2981_0_0j9
  · exact n2981_0_0j10
private theorem n2982_0_0j0 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t0
private theorem n2982_0_0j1 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t1
private theorem n2982_0_0j2 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t2
private theorem n2982_0_0j3 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t3
private theorem n2982_0_0j5 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t5
private theorem n2982_0_0j6 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2982_0_0v (fun _ => activeSpan124) n2982_0_0t6
private theorem n2982_0_0j7 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t7
private theorem n2982_0_0j8 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t8
private theorem n2982_0_0j9 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2982_0_0v (by simp) n2982_0_0t9
private theorem n2982_0_0j4 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2982_valid endpointValue2983_valid endpointPass2982_4
private theorem n2982_0_0j10 : SpanFeatureComponent (atomOwner ⟨2982,by decide⟩) 124 (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) (⟨55289287,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2982_valid endpointValue2983_valid endpointPass2982_10
theorem atomReplay2982 : Numerics.SpanFeatureBounds (atomOwner ⟨2982,by decide⟩) (atomSpan ⟨2982,by decide⟩) (atomLeft ⟨2982,by decide⟩) (atomRight ⟨2982,by decide⟩) := by
  have hs : atomSpan ⟨2982,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2982,by decide⟩ = (⟨3538483973,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2982,by decide⟩ = (⟨55289287,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2982_0_0j0
  · exact n2982_0_0j1
  · exact n2982_0_0j2
  · exact n2982_0_0j3
  · exact n2982_0_0j4
  · exact n2982_0_0j5
  · exact n2982_0_0j6
  · exact n2982_0_0j7
  · exact n2982_0_0j8
  · exact n2982_0_0j9
  · exact n2982_0_0j10
private theorem n2983_0_0j0 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t0
private theorem n2983_0_0j1 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t1
private theorem n2983_0_0j2 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t2
private theorem n2983_0_0j3 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t3
private theorem n2983_0_0j5 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t5
private theorem n2983_0_0j6 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2983_0_0v (fun _ => activeSpan124) n2983_0_0t6
private theorem n2983_0_0j7 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t7
private theorem n2983_0_0j8 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t8
private theorem n2983_0_0j9 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2983_0_0v (by simp) n2983_0_0t9
private theorem n2983_0_0j4 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2983_valid endpointValue2984_valid endpointPass2983_4
private theorem n2983_0_0j10 : SpanFeatureComponent (atomOwner ⟨2983,by decide⟩) 124 (⟨55289287,88473600,by decide,by decide⟩ : ℚ) (⟨131057177,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2983_valid endpointValue2984_valid endpointPass2983_10
theorem atomReplay2983 : Numerics.SpanFeatureBounds (atomOwner ⟨2983,by decide⟩) (atomSpan ⟨2983,by decide⟩) (atomLeft ⟨2983,by decide⟩) (atomRight ⟨2983,by decide⟩) := by
  have hs : atomSpan ⟨2983,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2983,by decide⟩ = (⟨55289287,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2983,by decide⟩ = (⟨131057177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2983_0_0j0
  · exact n2983_0_0j1
  · exact n2983_0_0j2
  · exact n2983_0_0j3
  · exact n2983_0_0j4
  · exact n2983_0_0j5
  · exact n2983_0_0j6
  · exact n2983_0_0j7
  · exact n2983_0_0j8
  · exact n2983_0_0j9
  · exact n2983_0_0j10
private theorem n2984_0_0j0 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t0
private theorem n2984_0_0j1 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t1
private theorem n2984_0_0j2 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t2
private theorem n2984_0_0j3 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t3
private theorem n2984_0_0j5 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t5
private theorem n2984_0_0j6 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2984_0_0v (fun _ => activeSpan124) n2984_0_0t6
private theorem n2984_0_0j7 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t7
private theorem n2984_0_0j8 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t8
private theorem n2984_0_0j9 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2984_0_0v (by simp) n2984_0_0t9
private theorem n2984_0_0j4 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2984_valid endpointValue2985_valid endpointPass2984_4
private theorem n2984_0_0j10 : SpanFeatureComponent (atomOwner ⟨2984,by decide⟩) 124 (⟨131057177,209715200,by decide,by decide⟩ : ℚ) (⟨17692861,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2984_valid endpointValue2985_valid endpointPass2984_10
theorem atomReplay2984 : Numerics.SpanFeatureBounds (atomOwner ⟨2984,by decide⟩) (atomSpan ⟨2984,by decide⟩) (atomLeft ⟨2984,by decide⟩) (atomRight ⟨2984,by decide⟩) := by
  have hs : atomSpan ⟨2984,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2984,by decide⟩ = (⟨131057177,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2984,by decide⟩ = (⟨17692861,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2984_0_0j0
  · exact n2984_0_0j1
  · exact n2984_0_0j2
  · exact n2984_0_0j3
  · exact n2984_0_0j4
  · exact n2984_0_0j5
  · exact n2984_0_0j6
  · exact n2984_0_0j7
  · exact n2984_0_0j8
  · exact n2984_0_0j9
  · exact n2984_0_0j10
private theorem n2985_0_0j0 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t0
private theorem n2985_0_0j1 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t1
private theorem n2985_0_0j2 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t2
private theorem n2985_0_0j3 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t3
private theorem n2985_0_0j5 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t5
private theorem n2985_0_0j6 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2985_0_0v (fun _ => activeSpan124) n2985_0_0t6
private theorem n2985_0_0j7 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t7
private theorem n2985_0_0j8 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t8
private theorem n2985_0_0j9 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2985_0_0v (by simp) n2985_0_0t9
private theorem n2985_0_0j4 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2985_valid endpointValue2986_valid endpointPass2985_4
private theorem n2985_0_0j10 : SpanFeatureComponent (atomOwner ⟨2985,by decide⟩) 124 (⟨17692861,28311552,by decide,by decide⟩ : ℚ) (⟨141543985,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2985_valid endpointValue2986_valid endpointPass2985_10
theorem atomReplay2985 : Numerics.SpanFeatureBounds (atomOwner ⟨2985,by decide⟩) (atomSpan ⟨2985,by decide⟩) (atomLeft ⟨2985,by decide⟩) (atomRight ⟨2985,by decide⟩) := by
  have hs : atomSpan ⟨2985,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2985,by decide⟩ = (⟨17692861,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2985,by decide⟩ = (⟨141543985,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2985_0_0j0
  · exact n2985_0_0j1
  · exact n2985_0_0j2
  · exact n2985_0_0j3
  · exact n2985_0_0j4
  · exact n2985_0_0j5
  · exact n2985_0_0j6
  · exact n2985_0_0j7
  · exact n2985_0_0j8
  · exact n2985_0_0j9
  · exact n2985_0_0j10
private theorem n2986_0_0j0 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t0
private theorem n2986_0_0j1 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t1
private theorem n2986_0_0j2 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t2
private theorem n2986_0_0j3 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t3
private theorem n2986_0_0j5 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t5
private theorem n2986_0_0j6 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2986_0_0v (fun _ => activeSpan124) n2986_0_0t6
private theorem n2986_0_0j7 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t7
private theorem n2986_0_0j8 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t8
private theorem n2986_0_0j9 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2986_0_0v (by simp) n2986_0_0t9
private theorem n2986_0_0j4 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2986_valid endpointValue2987_valid endpointPass2986_4
private theorem n2986_0_0j10 : SpanFeatureComponent (atomOwner ⟨2986,by decide⟩) 124 (⟨141543985,226492416,by decide,by decide⟩ : ℚ) (⟨255977,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2986_valid endpointValue2987_valid endpointPass2986_10
theorem atomReplay2986 : Numerics.SpanFeatureBounds (atomOwner ⟨2986,by decide⟩) (atomSpan ⟨2986,by decide⟩) (atomLeft ⟨2986,by decide⟩) (atomRight ⟨2986,by decide⟩) := by
  have hs : atomSpan ⟨2986,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2986,by decide⟩ = (⟨141543985,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2986,by decide⟩ = (⟨255977,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2986_0_0j0
  · exact n2986_0_0j1
  · exact n2986_0_0j2
  · exact n2986_0_0j3
  · exact n2986_0_0j4
  · exact n2986_0_0j5
  · exact n2986_0_0j6
  · exact n2986_0_0j7
  · exact n2986_0_0j8
  · exact n2986_0_0j9
  · exact n2986_0_0j10
private theorem n2987_0_0j0 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t0
private theorem n2987_0_0j1 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t1
private theorem n2987_0_0j2 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t2
private theorem n2987_0_0j3 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t3
private theorem n2987_0_0j5 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t5
private theorem n2987_0_0j6 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2987_0_0v (fun _ => activeSpan124) n2987_0_0t6
private theorem n2987_0_0j7 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t7
private theorem n2987_0_0j8 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t8
private theorem n2987_0_0j9 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2987_0_0v (by simp) n2987_0_0t9
private theorem n2987_0_0j4 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2987_valid endpointValue2988_valid endpointPass2987_4
private theorem n2987_0_0j10 : SpanFeatureComponent (atomOwner ⟨2987,by decide⟩) 124 (⟨255977,409600,by decide,by decide⟩ : ℚ) (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2987_valid endpointValue2988_valid endpointPass2987_10
theorem atomReplay2987 : Numerics.SpanFeatureBounds (atomOwner ⟨2987,by decide⟩) (atomSpan ⟨2987,by decide⟩) (atomLeft ⟨2987,by decide⟩) (atomRight ⟨2987,by decide⟩) := by
  have hs : atomSpan ⟨2987,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2987,by decide⟩ = (⟨255977,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2987,by decide⟩ = (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2987_0_0j0
  · exact n2987_0_0j1
  · exact n2987_0_0j2
  · exact n2987_0_0j3
  · exact n2987_0_0j4
  · exact n2987_0_0j5
  · exact n2987_0_0j6
  · exact n2987_0_0j7
  · exact n2987_0_0j8
  · exact n2987_0_0j9
  · exact n2987_0_0j10
private theorem n2988_0_0j0 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t0
private theorem n2988_0_0j1 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t1
private theorem n2988_0_0j2 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t2
private theorem n2988_0_0j3 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t3
private theorem n2988_0_0j5 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t5
private theorem n2988_0_0j6 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2988_0_0v (fun _ => activeSpan124) n2988_0_0t6
private theorem n2988_0_0j7 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t7
private theorem n2988_0_0j8 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t8
private theorem n2988_0_0j9 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2988_0_0v (by simp) n2988_0_0t9
private theorem n2988_0_0j4 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2988_valid endpointValue2989_valid endpointPass2988_4
private theorem n2988_0_0j10 : SpanFeatureComponent (atomOwner ⟨2988,by decide⟩) 124 (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) (⟨442334483,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2988_valid endpointValue2989_valid endpointPass2988_10
theorem atomReplay2988 : Numerics.SpanFeatureBounds (atomOwner ⟨2988,by decide⟩) (atomSpan ⟨2988,by decide⟩) (atomLeft ⟨2988,by decide⟩) (atomRight ⟨2988,by decide⟩) := by
  have hs : atomSpan ⟨2988,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2988,by decide⟩ = (⟨3538651463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2988,by decide⟩ = (⟨442334483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2988_0_0j0
  · exact n2988_0_0j1
  · exact n2988_0_0j2
  · exact n2988_0_0j3
  · exact n2988_0_0j4
  · exact n2988_0_0j5
  · exact n2988_0_0j6
  · exact n2988_0_0j7
  · exact n2988_0_0j8
  · exact n2988_0_0j9
  · exact n2988_0_0j10
private theorem n2989_0_0j0 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t0
private theorem n2989_0_0j1 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t1
private theorem n2989_0_0j2 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t2
private theorem n2989_0_0j3 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t3
private theorem n2989_0_0j5 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t5
private theorem n2989_0_0j6 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2989_0_0v (fun _ => activeSpan124) n2989_0_0t6
private theorem n2989_0_0j7 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t7
private theorem n2989_0_0j8 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t8
private theorem n2989_0_0j9 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2989_0_0v (by simp) n2989_0_0t9
private theorem n2989_0_0j4 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2989_valid endpointValue2990_valid endpointPass2989_4
private theorem n2989_0_0j10 : SpanFeatureComponent (atomOwner ⟨2989,by decide⟩) 124 (⟨442334483,707788800,by decide,by decide⟩ : ℚ) (⟨26212587,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2989_valid endpointValue2990_valid endpointPass2989_10
theorem atomReplay2989 : Numerics.SpanFeatureBounds (atomOwner ⟨2989,by decide⟩) (atomSpan ⟨2989,by decide⟩) (atomLeft ⟨2989,by decide⟩) (atomRight ⟨2989,by decide⟩) := by
  have hs : atomSpan ⟨2989,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2989,by decide⟩ = (⟨442334483,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2989,by decide⟩ = (⟨26212587,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2989_0_0j0
  · exact n2989_0_0j1
  · exact n2989_0_0j2
  · exact n2989_0_0j3
  · exact n2989_0_0j4
  · exact n2989_0_0j5
  · exact n2989_0_0j6
  · exact n2989_0_0j7
  · exact n2989_0_0j8
  · exact n2989_0_0j9
  · exact n2989_0_0j10
private theorem n2990_0_0j0 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t0
private theorem n2990_0_0j1 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t1
private theorem n2990_0_0j2 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t2
private theorem n2990_0_0j3 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t3
private theorem n2990_0_0j5 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t5
private theorem n2990_0_0j6 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2990_0_0v (fun _ => activeSpan124) n2990_0_0t6
private theorem n2990_0_0j7 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t7
private theorem n2990_0_0j8 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t8
private theorem n2990_0_0j9 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2990_0_0v (by simp) n2990_0_0t9
private theorem n2990_0_0j4 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2990_valid endpointValue2991_valid endpointPass2990_4
private theorem n2990_0_0j10 : SpanFeatureComponent (atomOwner ⟨2990,by decide⟩) 124 (⟨26212587,41943040,by decide,by decide⟩ : ℚ) (⟨2211701,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2990_valid endpointValue2991_valid endpointPass2990_10
theorem atomReplay2990 : Numerics.SpanFeatureBounds (atomOwner ⟨2990,by decide⟩) (atomSpan ⟨2990,by decide⟩) (atomLeft ⟨2990,by decide⟩) (atomRight ⟨2990,by decide⟩) := by
  have hs : atomSpan ⟨2990,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2990,by decide⟩ = (⟨26212587,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2990,by decide⟩ = (⟨2211701,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2990_0_0j0
  · exact n2990_0_0j1
  · exact n2990_0_0j2
  · exact n2990_0_0j3
  · exact n2990_0_0j4
  · exact n2990_0_0j5
  · exact n2990_0_0j6
  · exact n2990_0_0j7
  · exact n2990_0_0j8
  · exact n2990_0_0j9
  · exact n2990_0_0j10
private theorem n2991_0_0j0 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t0
private theorem n2991_0_0j1 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t1
private theorem n2991_0_0j2 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t2
private theorem n2991_0_0j3 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t3
private theorem n2991_0_0j5 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t5
private theorem n2991_0_0j6 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2991_0_0v (fun _ => activeSpan124) n2991_0_0t6
private theorem n2991_0_0j7 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t7
private theorem n2991_0_0j8 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t8
private theorem n2991_0_0j9 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2991_0_0v (by simp) n2991_0_0t9
private theorem n2991_0_0j4 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2991_valid endpointValue2992_valid endpointPass2991_4
private theorem n2991_0_0j10 : SpanFeatureComponent (atomOwner ⟨2991,by decide⟩) 124 (⟨2211701,3538944,by decide,by decide⟩ : ℚ) (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2991_valid endpointValue2992_valid endpointPass2991_10
theorem atomReplay2991 : Numerics.SpanFeatureBounds (atomOwner ⟨2991,by decide⟩) (atomSpan ⟨2991,by decide⟩) (atomLeft ⟨2991,by decide⟩) (atomRight ⟨2991,by decide⟩) := by
  have hs : atomSpan ⟨2991,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2991,by decide⟩ = (⟨2211701,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2991,by decide⟩ = (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2991_0_0j0
  · exact n2991_0_0j1
  · exact n2991_0_0j2
  · exact n2991_0_0j3
  · exact n2991_0_0j4
  · exact n2991_0_0j5
  · exact n2991_0_0j6
  · exact n2991_0_0j7
  · exact n2991_0_0j8
  · exact n2991_0_0j9
  · exact n2991_0_0j10
private theorem n2992_0_0j0 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t0
private theorem n2992_0_0j1 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t1
private theorem n2992_0_0j2 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t2
private theorem n2992_0_0j3 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t3
private theorem n2992_0_0j5 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t5
private theorem n2992_0_0j6 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2992_0_0v (fun _ => activeSpan124) n2992_0_0t6
private theorem n2992_0_0j7 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t7
private theorem n2992_0_0j8 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t8
private theorem n2992_0_0j9 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2992_0_0v (by simp) n2992_0_0t9
private theorem n2992_0_0j4 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2992_valid endpointValue2993_valid endpointPass2992_4
private theorem n2992_0_0j10 : SpanFeatureComponent (atomOwner ⟨2992,by decide⟩) 124 (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) (⟨16383163,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2992_valid endpointValue2993_valid endpointPass2992_10
theorem atomReplay2992 : Numerics.SpanFeatureBounds (atomOwner ⟨2992,by decide⟩) (atomSpan ⟨2992,by decide⟩) (atomLeft ⟨2992,by decide⟩) (atomRight ⟨2992,by decide⟩) := by
  have hs : atomSpan ⟨2992,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2992,by decide⟩ = (⟨3538742923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2992,by decide⟩ = (⟨16383163,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2992_0_0j0
  · exact n2992_0_0j1
  · exact n2992_0_0j2
  · exact n2992_0_0j3
  · exact n2992_0_0j4
  · exact n2992_0_0j5
  · exact n2992_0_0j6
  · exact n2992_0_0j7
  · exact n2992_0_0j8
  · exact n2992_0_0j9
  · exact n2992_0_0j10
private theorem n2993_0_0j0 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t0
private theorem n2993_0_0j1 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t1
private theorem n2993_0_0j2 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t2
private theorem n2993_0_0j3 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t3
private theorem n2993_0_0j5 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t5
private theorem n2993_0_0j6 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2993_0_0v (fun _ => activeSpan124) n2993_0_0t6
private theorem n2993_0_0j7 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t7
private theorem n2993_0_0j8 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t8
private theorem n2993_0_0j9 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2993_0_0v (by simp) n2993_0_0t9
private theorem n2993_0_0j4 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2993_valid endpointValue2994_valid endpointPass2993_4
private theorem n2993_0_0j10 : SpanFeatureComponent (atomOwner ⟨2993,by decide⟩) 124 (⟨16383163,26214400,by decide,by decide⟩ : ℚ) (⟨172793,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2993_valid endpointValue2994_valid endpointPass2993_10
theorem atomReplay2993 : Numerics.SpanFeatureBounds (atomOwner ⟨2993,by decide⟩) (atomSpan ⟨2993,by decide⟩) (atomLeft ⟨2993,by decide⟩) (atomRight ⟨2993,by decide⟩) := by
  have hs : atomSpan ⟨2993,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2993,by decide⟩ = (⟨16383163,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2993,by decide⟩ = (⟨172793,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2993_0_0j0
  · exact n2993_0_0j1
  · exact n2993_0_0j2
  · exact n2993_0_0j3
  · exact n2993_0_0j4
  · exact n2993_0_0j5
  · exact n2993_0_0j6
  · exact n2993_0_0j7
  · exact n2993_0_0j8
  · exact n2993_0_0j9
  · exact n2993_0_0j10
private theorem n2994_0_0j0 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t0
private theorem n2994_0_0j1 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t1
private theorem n2994_0_0j2 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t2
private theorem n2994_0_0j3 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t3
private theorem n2994_0_0j5 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t5
private theorem n2994_0_0j6 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2994_0_0v (fun _ => activeSpan124) n2994_0_0t6
private theorem n2994_0_0j7 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t7
private theorem n2994_0_0j8 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t8
private theorem n2994_0_0j9 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2994_0_0v (by simp) n2994_0_0t9
private theorem n2994_0_0j4 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2994_valid endpointValue2995_valid endpointPass2994_4
private theorem n2994_0_0j10 : SpanFeatureComponent (atomOwner ⟨2994,by decide⟩) 124 (⟨172793,276480,by decide,by decide⟩ : ℚ) (⟨442354231,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2994_valid endpointValue2995_valid endpointPass2994_10
theorem atomReplay2994 : Numerics.SpanFeatureBounds (atomOwner ⟨2994,by decide⟩) (atomSpan ⟨2994,by decide⟩) (atomLeft ⟨2994,by decide⟩) (atomRight ⟨2994,by decide⟩) := by
  have hs : atomSpan ⟨2994,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2994,by decide⟩ = (⟨172793,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2994,by decide⟩ = (⟨442354231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2994_0_0j0
  · exact n2994_0_0j1
  · exact n2994_0_0j2
  · exact n2994_0_0j3
  · exact n2994_0_0j4
  · exact n2994_0_0j5
  · exact n2994_0_0j6
  · exact n2994_0_0j7
  · exact n2994_0_0j8
  · exact n2994_0_0j9
  · exact n2994_0_0j10
private theorem n2995_0_0j0 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t0
private theorem n2995_0_0j1 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t1
private theorem n2995_0_0j2 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t2
private theorem n2995_0_0j3 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t3
private theorem n2995_0_0j5 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t5
private theorem n2995_0_0j6 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2995_0_0v (fun _ => activeSpan124) n2995_0_0t6
private theorem n2995_0_0j7 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t7
private theorem n2995_0_0j8 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t8
private theorem n2995_0_0j9 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2995_0_0v (by simp) n2995_0_0t9
private theorem n2995_0_0j4 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2995_valid endpointValue2996_valid endpointPass2995_4
private theorem n2995_0_0j10 : SpanFeatureComponent (atomOwner ⟨2995,by decide⟩) 124 (⟨442354231,707788800,by decide,by decide⟩ : ℚ) (⟨2047953,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2995_valid endpointValue2996_valid endpointPass2995_10
theorem atomReplay2995 : Numerics.SpanFeatureBounds (atomOwner ⟨2995,by decide⟩) (atomSpan ⟨2995,by decide⟩) (atomLeft ⟨2995,by decide⟩) (atomRight ⟨2995,by decide⟩) := by
  have hs : atomSpan ⟨2995,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2995,by decide⟩ = (⟨442354231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2995,by decide⟩ = (⟨2047953,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2995_0_0j0
  · exact n2995_0_0j1
  · exact n2995_0_0j2
  · exact n2995_0_0j3
  · exact n2995_0_0j4
  · exact n2995_0_0j5
  · exact n2995_0_0j6
  · exact n2995_0_0j7
  · exact n2995_0_0j8
  · exact n2995_0_0j9
  · exact n2995_0_0j10
private theorem n2996_0_0j0 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t0
private theorem n2996_0_0j1 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t1
private theorem n2996_0_0j2 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t2
private theorem n2996_0_0j3 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t3
private theorem n2996_0_0j5 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t5
private theorem n2996_0_0j6 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2996_0_0v (fun _ => activeSpan124) n2996_0_0t6
private theorem n2996_0_0j7 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t7
private theorem n2996_0_0j8 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t8
private theorem n2996_0_0j9 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2996_0_0v (by simp) n2996_0_0t9
private theorem n2996_0_0j4 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2996_valid endpointValue2997_valid endpointPass2996_4
private theorem n2996_0_0j10 : SpanFeatureComponent (atomOwner ⟨2996,by decide⟩) 124 (⟨2047953,3276800,by decide,by decide⟩ : ℚ) (⟨17694437,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2996_valid endpointValue2997_valid endpointPass2996_10
theorem atomReplay2996 : Numerics.SpanFeatureBounds (atomOwner ⟨2996,by decide⟩) (atomSpan ⟨2996,by decide⟩) (atomLeft ⟨2996,by decide⟩) (atomRight ⟨2996,by decide⟩) := by
  have hs : atomSpan ⟨2996,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2996,by decide⟩ = (⟨2047953,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2996,by decide⟩ = (⟨17694437,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2996_0_0j0
  · exact n2996_0_0j1
  · exact n2996_0_0j2
  · exact n2996_0_0j3
  · exact n2996_0_0j4
  · exact n2996_0_0j5
  · exact n2996_0_0j6
  · exact n2996_0_0j7
  · exact n2996_0_0j8
  · exact n2996_0_0j9
  · exact n2996_0_0j10
private theorem n2997_0_0j0 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t0
private theorem n2997_0_0j1 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t1
private theorem n2997_0_0j2 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t2
private theorem n2997_0_0j3 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t3
private theorem n2997_0_0j5 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t5
private theorem n2997_0_0j6 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2997_0_0v (fun _ => activeSpan124) n2997_0_0t6
private theorem n2997_0_0j7 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t7
private theorem n2997_0_0j8 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t8
private theorem n2997_0_0j9 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2997_0_0v (by simp) n2997_0_0t9
private theorem n2997_0_0j4 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2997_valid endpointValue2998_valid endpointPass2997_4
private theorem n2997_0_0j10 : SpanFeatureComponent (atomOwner ⟨2997,by decide⟩) 124 (⟨17694437,28311552,by decide,by decide⟩ : ℚ) (⟨6911929,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2997_valid endpointValue2998_valid endpointPass2997_10
theorem atomReplay2997 : Numerics.SpanFeatureBounds (atomOwner ⟨2997,by decide⟩) (atomSpan ⟨2997,by decide⟩) (atomLeft ⟨2997,by decide⟩) (atomRight ⟨2997,by decide⟩) := by
  have hs : atomSpan ⟨2997,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2997,by decide⟩ = (⟨17694437,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2997,by decide⟩ = (⟨6911929,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2997_0_0j0
  · exact n2997_0_0j1
  · exact n2997_0_0j2
  · exact n2997_0_0j3
  · exact n2997_0_0j4
  · exact n2997_0_0j5
  · exact n2997_0_0j6
  · exact n2997_0_0j7
  · exact n2997_0_0j8
  · exact n2997_0_0j9
  · exact n2997_0_0j10
private theorem n2998_0_0j0 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t0
private theorem n2998_0_0j1 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t1
private theorem n2998_0_0j2 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t2
private theorem n2998_0_0j3 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t3
private theorem n2998_0_0j5 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t5
private theorem n2998_0_0j6 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2998_0_0v (fun _ => activeSpan124) n2998_0_0t6
private theorem n2998_0_0j7 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t7
private theorem n2998_0_0j8 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t8
private theorem n2998_0_0j9 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2998_0_0v (by simp) n2998_0_0t9
private theorem n2998_0_0j4 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2998_valid endpointValue2999_valid endpointPass2998_4
private theorem n2998_0_0j10 : SpanFeatureComponent (atomOwner ⟨2998,by decide⟩) 124 (⟨6911929,11059200,by decide,by decide⟩ : ℚ) (⟨5,8,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2998_valid endpointValue2999_valid endpointPass2998_10
theorem atomReplay2998 : Numerics.SpanFeatureBounds (atomOwner ⟨2998,by decide⟩) (atomSpan ⟨2998,by decide⟩) (atomLeft ⟨2998,by decide⟩) (atomRight ⟨2998,by decide⟩) := by
  have hs : atomSpan ⟨2998,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2998,by decide⟩ = (⟨6911929,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2998,by decide⟩ = (⟨5,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2998_0_0j0
  · exact n2998_0_0j1
  · exact n2998_0_0j2
  · exact n2998_0_0j3
  · exact n2998_0_0j4
  · exact n2998_0_0j5
  · exact n2998_0_0j6
  · exact n2998_0_0j7
  · exact n2998_0_0j8
  · exact n2998_0_0j9
  · exact n2998_0_0j10
private theorem n2999_0_0j0 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t0
private theorem n2999_0_0j1 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t1
private theorem n2999_0_0j2 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t2
private theorem n2999_0_0j3 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t3
private theorem n2999_0_0j5 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t5
private theorem n2999_0_0j6 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n2999_0_0v (fun _ => activeSpan125) n2999_0_0t6
private theorem n2999_0_0j7 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t7
private theorem n2999_0_0j8 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t8
private theorem n2999_0_0j9 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2999_0_0v (by simp) n2999_0_0t9
private theorem n2999_0_0j4 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2999_valid endpointValue3000_valid endpointPass2999_4
private theorem n2999_0_0j10 : SpanFeatureComponent (atomOwner ⟨2999,by decide⟩) 125 (⟨5,8,by decide,by decide⟩ : ℚ) (⟨6912071,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2999_valid endpointValue3000_valid endpointPass2999_10
theorem atomReplay2999 : Numerics.SpanFeatureBounds (atomOwner ⟨2999,by decide⟩) (atomSpan ⟨2999,by decide⟩) (atomLeft ⟨2999,by decide⟩) (atomRight ⟨2999,by decide⟩) := by
  have hs : atomSpan ⟨2999,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨2999,by decide⟩ = (⟨5,8,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2999,by decide⟩ = (⟨6912071,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2999_0_0j0
  · exact n2999_0_0j1
  · exact n2999_0_0j2
  · exact n2999_0_0j3
  · exact n2999_0_0j4
  · exact n2999_0_0j5
  · exact n2999_0_0j6
  · exact n2999_0_0j7
  · exact n2999_0_0j8
  · exact n2999_0_0j9
  · exact n2999_0_0j10
private theorem n3000_0_0j0 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t0
private theorem n3000_0_0j1 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t1
private theorem n3000_0_0j2 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t2
private theorem n3000_0_0j3 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t3
private theorem n3000_0_0j5 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t5
private theorem n3000_0_0j6 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3000_0_0v (fun _ => activeSpan125) n3000_0_0t6
private theorem n3000_0_0j7 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t7
private theorem n3000_0_0j8 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t8
private theorem n3000_0_0j9 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3000_0_0v (by simp) n3000_0_0t9
private theorem n3000_0_0j4 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3000_valid endpointValue3001_valid endpointPass3000_4
private theorem n3000_0_0j10 : SpanFeatureComponent (atomOwner ⟨3000,by decide⟩) 125 (⟨6912071,11059200,by decide,by decide⟩ : ℚ) (⟨17695003,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3000_valid endpointValue3001_valid endpointPass3000_10
theorem atomReplay3000 : Numerics.SpanFeatureBounds (atomOwner ⟨3000,by decide⟩) (atomSpan ⟨3000,by decide⟩) (atomLeft ⟨3000,by decide⟩) (atomRight ⟨3000,by decide⟩) := by
  have hs : atomSpan ⟨3000,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3000,by decide⟩ = (⟨6912071,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3000,by decide⟩ = (⟨17695003,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3000_0_0j0
  · exact n3000_0_0j1
  · exact n3000_0_0j2
  · exact n3000_0_0j3
  · exact n3000_0_0j4
  · exact n3000_0_0j5
  · exact n3000_0_0j6
  · exact n3000_0_0j7
  · exact n3000_0_0j8
  · exact n3000_0_0j9
  · exact n3000_0_0j10
private theorem n3001_0_0j0 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t0
private theorem n3001_0_0j1 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t1
private theorem n3001_0_0j2 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t2
private theorem n3001_0_0j3 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t3
private theorem n3001_0_0j5 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t5
private theorem n3001_0_0j6 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3001_0_0v (fun _ => activeSpan125) n3001_0_0t6
private theorem n3001_0_0j7 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t7
private theorem n3001_0_0j8 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t8
private theorem n3001_0_0j9 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3001_0_0v (by simp) n3001_0_0t9
private theorem n3001_0_0j4 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3001_valid endpointValue3002_valid endpointPass3001_4
private theorem n3001_0_0j10 : SpanFeatureComponent (atomOwner ⟨3001,by decide⟩) 125 (⟨17695003,28311552,by decide,by decide⟩ : ℚ) (⟨2048047,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3001_valid endpointValue3002_valid endpointPass3001_10
theorem atomReplay3001 : Numerics.SpanFeatureBounds (atomOwner ⟨3001,by decide⟩) (atomSpan ⟨3001,by decide⟩) (atomLeft ⟨3001,by decide⟩) (atomRight ⟨3001,by decide⟩) := by
  have hs : atomSpan ⟨3001,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3001,by decide⟩ = (⟨17695003,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3001,by decide⟩ = (⟨2048047,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3001_0_0j0
  · exact n3001_0_0j1
  · exact n3001_0_0j2
  · exact n3001_0_0j3
  · exact n3001_0_0j4
  · exact n3001_0_0j5
  · exact n3001_0_0j6
  · exact n3001_0_0j7
  · exact n3001_0_0j8
  · exact n3001_0_0j9
  · exact n3001_0_0j10
private theorem n3002_0_0j0 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t0
private theorem n3002_0_0j1 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t1
private theorem n3002_0_0j2 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t2
private theorem n3002_0_0j3 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t3
private theorem n3002_0_0j5 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t5
private theorem n3002_0_0j6 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3002_0_0v (fun _ => activeSpan125) n3002_0_0t6
private theorem n3002_0_0j7 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t7
private theorem n3002_0_0j8 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t8
private theorem n3002_0_0j9 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3002_0_0v (by simp) n3002_0_0t9
private theorem n3002_0_0j4 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3002_valid endpointValue3003_valid endpointPass3002_4
private theorem n3002_0_0j10 : SpanFeatureComponent (atomOwner ⟨3002,by decide⟩) 125 (⟨2048047,3276800,by decide,by decide⟩ : ℚ) (⟨442381769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3002_valid endpointValue3003_valid endpointPass3002_10
theorem atomReplay3002 : Numerics.SpanFeatureBounds (atomOwner ⟨3002,by decide⟩) (atomSpan ⟨3002,by decide⟩) (atomLeft ⟨3002,by decide⟩) (atomRight ⟨3002,by decide⟩) := by
  have hs : atomSpan ⟨3002,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3002,by decide⟩ = (⟨2048047,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3002,by decide⟩ = (⟨442381769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3002_0_0j0
  · exact n3002_0_0j1
  · exact n3002_0_0j2
  · exact n3002_0_0j3
  · exact n3002_0_0j4
  · exact n3002_0_0j5
  · exact n3002_0_0j6
  · exact n3002_0_0j7
  · exact n3002_0_0j8
  · exact n3002_0_0j9
  · exact n3002_0_0j10
private theorem n3003_0_0j0 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t0
private theorem n3003_0_0j1 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t1
private theorem n3003_0_0j2 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t2
private theorem n3003_0_0j3 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t3
private theorem n3003_0_0j5 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t5
private theorem n3003_0_0j6 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3003_0_0v (fun _ => activeSpan125) n3003_0_0t6
private theorem n3003_0_0j7 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t7
private theorem n3003_0_0j8 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t8
private theorem n3003_0_0j9 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3003_0_0v (by simp) n3003_0_0t9
private theorem n3003_0_0j4 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3003_valid endpointValue3004_valid endpointPass3003_4
private theorem n3003_0_0j10 : SpanFeatureComponent (atomOwner ⟨3003,by decide⟩) 125 (⟨442381769,707788800,by decide,by decide⟩ : ℚ) (⟨172807,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3003_valid endpointValue3004_valid endpointPass3003_10
theorem atomReplay3003 : Numerics.SpanFeatureBounds (atomOwner ⟨3003,by decide⟩) (atomSpan ⟨3003,by decide⟩) (atomLeft ⟨3003,by decide⟩) (atomRight ⟨3003,by decide⟩) := by
  have hs : atomSpan ⟨3003,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3003,by decide⟩ = (⟨442381769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3003,by decide⟩ = (⟨172807,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3003_0_0j0
  · exact n3003_0_0j1
  · exact n3003_0_0j2
  · exact n3003_0_0j3
  · exact n3003_0_0j4
  · exact n3003_0_0j5
  · exact n3003_0_0j6
  · exact n3003_0_0j7
  · exact n3003_0_0j8
  · exact n3003_0_0j9
  · exact n3003_0_0j10
private theorem n3004_0_0j0 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t0
private theorem n3004_0_0j1 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t1
private theorem n3004_0_0j2 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t2
private theorem n3004_0_0j3 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t3
private theorem n3004_0_0j5 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t5
private theorem n3004_0_0j6 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3004_0_0v (fun _ => activeSpan125) n3004_0_0t6
private theorem n3004_0_0j7 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t7
private theorem n3004_0_0j8 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t8
private theorem n3004_0_0j9 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3004_0_0v (by simp) n3004_0_0t9
private theorem n3004_0_0j4 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3004_valid endpointValue3005_valid endpointPass3004_4
private theorem n3004_0_0j10 : SpanFeatureComponent (atomOwner ⟨3004,by decide⟩) 125 (⟨172807,276480,by decide,by decide⟩ : ℚ) (⟨16384837,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3004_valid endpointValue3005_valid endpointPass3004_10
theorem atomReplay3004 : Numerics.SpanFeatureBounds (atomOwner ⟨3004,by decide⟩) (atomSpan ⟨3004,by decide⟩) (atomLeft ⟨3004,by decide⟩) (atomRight ⟨3004,by decide⟩) := by
  have hs : atomSpan ⟨3004,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3004,by decide⟩ = (⟨172807,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3004,by decide⟩ = (⟨16384837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3004_0_0j0
  · exact n3004_0_0j1
  · exact n3004_0_0j2
  · exact n3004_0_0j3
  · exact n3004_0_0j4
  · exact n3004_0_0j5
  · exact n3004_0_0j6
  · exact n3004_0_0j7
  · exact n3004_0_0j8
  · exact n3004_0_0j9
  · exact n3004_0_0j10
private theorem n3005_0_0j0 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t0
private theorem n3005_0_0j1 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t1
private theorem n3005_0_0j2 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t2
private theorem n3005_0_0j3 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t3
private theorem n3005_0_0j5 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t5
private theorem n3005_0_0j6 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3005_0_0v (fun _ => activeSpan125) n3005_0_0t6
private theorem n3005_0_0j7 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t7
private theorem n3005_0_0j8 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t8
private theorem n3005_0_0j9 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3005_0_0v (by simp) n3005_0_0t9
private theorem n3005_0_0j4 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3005_valid endpointValue3006_valid endpointPass3005_4
private theorem n3005_0_0j10 : SpanFeatureComponent (atomOwner ⟨3005,by decide⟩) 125 (⟨16384837,26214400,by decide,by decide⟩ : ℚ) (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3005_valid endpointValue3006_valid endpointPass3005_10
theorem atomReplay3005 : Numerics.SpanFeatureBounds (atomOwner ⟨3005,by decide⟩) (atomSpan ⟨3005,by decide⟩) (atomLeft ⟨3005,by decide⟩) (atomRight ⟨3005,by decide⟩) := by
  have hs : atomSpan ⟨3005,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3005,by decide⟩ = (⟨16384837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3005,by decide⟩ = (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3005_0_0j0
  · exact n3005_0_0j1
  · exact n3005_0_0j2
  · exact n3005_0_0j3
  · exact n3005_0_0j4
  · exact n3005_0_0j5
  · exact n3005_0_0j6
  · exact n3005_0_0j7
  · exact n3005_0_0j8
  · exact n3005_0_0j9
  · exact n3005_0_0j10
private theorem n3006_0_0j0 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t0
private theorem n3006_0_0j1 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t1
private theorem n3006_0_0j2 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t2
private theorem n3006_0_0j3 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t3
private theorem n3006_0_0j5 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t5
private theorem n3006_0_0j6 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3006_0_0v (fun _ => activeSpan125) n3006_0_0t6
private theorem n3006_0_0j7 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t7
private theorem n3006_0_0j8 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t8
private theorem n3006_0_0j9 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3006_0_0v (by simp) n3006_0_0t9
private theorem n3006_0_0j4 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3006_valid endpointValue3007_valid endpointPass3006_4
private theorem n3006_0_0j10 : SpanFeatureComponent (atomOwner ⟨3006,by decide⟩) 125 (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) (⟨2211979,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3006_valid endpointValue3007_valid endpointPass3006_10
theorem atomReplay3006 : Numerics.SpanFeatureBounds (atomOwner ⟨3006,by decide⟩) (atomSpan ⟨3006,by decide⟩) (atomLeft ⟨3006,by decide⟩) (atomRight ⟨3006,by decide⟩) := by
  have hs : atomSpan ⟨3006,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3006,by decide⟩ = (⟨3539145077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3006,by decide⟩ = (⟨2211979,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3006_0_0j0
  · exact n3006_0_0j1
  · exact n3006_0_0j2
  · exact n3006_0_0j3
  · exact n3006_0_0j4
  · exact n3006_0_0j5
  · exact n3006_0_0j6
  · exact n3006_0_0j7
  · exact n3006_0_0j8
  · exact n3006_0_0j9
  · exact n3006_0_0j10
private theorem n3007_0_0j0 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t0
private theorem n3007_0_0j1 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t1
private theorem n3007_0_0j2 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t2
private theorem n3007_0_0j3 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t3
private theorem n3007_0_0j5 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t5
private theorem n3007_0_0j6 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3007_0_0v (fun _ => activeSpan125) n3007_0_0t6
private theorem n3007_0_0j7 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t7
private theorem n3007_0_0j8 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t8
private theorem n3007_0_0j9 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3007_0_0v (by simp) n3007_0_0t9
private theorem n3007_0_0j4 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3007_valid endpointValue3008_valid endpointPass3007_4
private theorem n3007_0_0j10 : SpanFeatureComponent (atomOwner ⟨3007,by decide⟩) 125 (⟨2211979,3538944,by decide,by decide⟩ : ℚ) (⟨26216213,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3007_valid endpointValue3008_valid endpointPass3007_10
theorem atomReplay3007 : Numerics.SpanFeatureBounds (atomOwner ⟨3007,by decide⟩) (atomSpan ⟨3007,by decide⟩) (atomLeft ⟨3007,by decide⟩) (atomRight ⟨3007,by decide⟩) := by
  have hs : atomSpan ⟨3007,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3007,by decide⟩ = (⟨2211979,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3007,by decide⟩ = (⟨26216213,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3007_0_0j0
  · exact n3007_0_0j1
  · exact n3007_0_0j2
  · exact n3007_0_0j3
  · exact n3007_0_0j4
  · exact n3007_0_0j5
  · exact n3007_0_0j6
  · exact n3007_0_0j7
  · exact n3007_0_0j8
  · exact n3007_0_0j9
  · exact n3007_0_0j10

theorem replayPart93 : CoversIndices AtomReplayed 2976 3008 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2976 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2976
  · intro h
    exact atomReplay2977
  · intro h
    exact atomReplay2978
  · intro h
    exact atomReplay2979
  · intro h
    exact atomReplay2980
  · intro h
    exact atomReplay2981
  · intro h
    exact atomReplay2982
  · intro h
    exact atomReplay2983
  · intro h
    exact atomReplay2984
  · intro h
    exact atomReplay2985
  · intro h
    exact atomReplay2986
  · intro h
    exact atomReplay2987
  · intro h
    exact atomReplay2988
  · intro h
    exact atomReplay2989
  · intro h
    exact atomReplay2990
  · intro h
    exact atomReplay2991
  · intro h
    exact atomReplay2992
  · intro h
    exact atomReplay2993
  · intro h
    exact atomReplay2994
  · intro h
    exact atomReplay2995
  · intro h
    exact atomReplay2996
  · intro h
    exact atomReplay2997
  · intro h
    exact atomReplay2998
  · intro h
    exact atomReplay2999
  · intro h
    exact atomReplay3000
  · intro h
    exact atomReplay3001
  · intro h
    exact atomReplay3002
  · intro h
    exact atomReplay3003
  · intro h
    exact atomReplay3004
  · intro h
    exact atomReplay3005
  · intro h
    exact atomReplay3006
  · intro h
    exact atomReplay3007
end Frankl.CertificateFeature
