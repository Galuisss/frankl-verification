import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part090
import Frankl.CertificateFeatureReplay.Part088
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2880_0_0j0 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t0
private theorem n2880_0_0j1 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t1
private theorem n2880_0_0j2 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t2
private theorem n2880_0_0j3 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t3
private theorem n2880_0_0j5 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t5
private theorem n2880_0_0j6 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2880_0_0v (fun _ => activeSpan124) n2880_0_0t6
private theorem n2880_0_0j7 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t7
private theorem n2880_0_0j8 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t8
private theorem n2880_0_0j9 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2880_0_0v (by simp) n2880_0_0t9
private theorem n2880_0_0j4 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2880_valid endpointValue2881_valid endpointPass2880_4
private theorem n2880_0_0j10 : SpanFeatureComponent (atomOwner ⟨2880,by decide⟩) 124 (⟨141415861,226492416,by decide,by decide⟩ : ℚ) (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2880_valid endpointValue2881_valid endpointPass2880_10
theorem atomReplay2880 : Numerics.SpanFeatureBounds (atomOwner ⟨2880,by decide⟩) (atomSpan ⟨2880,by decide⟩) (atomLeft ⟨2880,by decide⟩) (atomRight ⟨2880,by decide⟩) := by
  have hs : atomSpan ⟨2880,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2880,by decide⟩ = (⟨141415861,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2880,by decide⟩ = (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2880_0_0j0
  · exact n2880_0_0j1
  · exact n2880_0_0j2
  · exact n2880_0_0j3
  · exact n2880_0_0j4
  · exact n2880_0_0j5
  · exact n2880_0_0j6
  · exact n2880_0_0j7
  · exact n2880_0_0j8
  · exact n2880_0_0j9
  · exact n2880_0_0j10
private theorem n2881_0_0j0 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t0
private theorem n2881_0_0j1 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t1
private theorem n2881_0_0j2 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t2
private theorem n2881_0_0j3 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t3
private theorem n2881_0_0j5 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t5
private theorem n2881_0_0j6 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2881_0_0v (fun _ => activeSpan124) n2881_0_0t6
private theorem n2881_0_0j7 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t7
private theorem n2881_0_0j8 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t8
private theorem n2881_0_0j9 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2881_0_0v (by simp) n2881_0_0t9
private theorem n2881_0_0j4 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2881_valid endpointValue2882_valid endpointPass2881_4
private theorem n2881_0_0j10 : SpanFeatureComponent (atomOwner ⟨2881,by decide⟩) 124 (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) (⟨2045991,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2881_valid endpointValue2882_valid endpointPass2881_10
theorem atomReplay2881 : Numerics.SpanFeatureBounds (atomOwner ⟨2881,by decide⟩) (atomSpan ⟨2881,by decide⟩) (atomLeft ⟨2881,by decide⟩) (atomRight ⟨2881,by decide⟩) := by
  have hs : atomSpan ⟨2881,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2881,by decide⟩ = (⟨28283476537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2881,by decide⟩ = (⟨2045991,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2881_0_0j0
  · exact n2881_0_0j1
  · exact n2881_0_0j2
  · exact n2881_0_0j3
  · exact n2881_0_0j4
  · exact n2881_0_0j5
  · exact n2881_0_0j6
  · exact n2881_0_0j7
  · exact n2881_0_0j8
  · exact n2881_0_0j9
  · exact n2881_0_0j10
private theorem n2882_0_0j0 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t0
private theorem n2882_0_0j1 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t1
private theorem n2882_0_0j2 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t2
private theorem n2882_0_0j3 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t3
private theorem n2882_0_0j5 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t5
private theorem n2882_0_0j6 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2882_0_0v (fun _ => activeSpan124) n2882_0_0t6
private theorem n2882_0_0j7 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t7
private theorem n2882_0_0j8 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t8
private theorem n2882_0_0j9 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2882_0_0v (by simp) n2882_0_0t9
private theorem n2882_0_0j4 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2882_valid endpointValue2883_valid endpointPass2882_4
private theorem n2882_0_0j10 : SpanFeatureComponent (atomOwner ⟨2882,by decide⟩) 124 (⟨2045991,3276800,by decide,by decide⟩ : ℚ) (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2882_valid endpointValue2883_valid endpointPass2882_10
theorem atomReplay2882 : Numerics.SpanFeatureBounds (atomOwner ⟨2882,by decide⟩) (atomSpan ⟨2882,by decide⟩) (atomLeft ⟨2882,by decide⟩) (atomRight ⟨2882,by decide⟩) := by
  have hs : atomSpan ⟨2882,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2882,by decide⟩ = (⟨2045991,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2882,by decide⟩ = (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2882_0_0j0
  · exact n2882_0_0j1
  · exact n2882_0_0j2
  · exact n2882_0_0j3
  · exact n2882_0_0j4
  · exact n2882_0_0j5
  · exact n2882_0_0j6
  · exact n2882_0_0j7
  · exact n2882_0_0j8
  · exact n2882_0_0j9
  · exact n2882_0_0j10
private theorem n2883_0_0j0 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t0
private theorem n2883_0_0j1 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t1
private theorem n2883_0_0j2 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t2
private theorem n2883_0_0j3 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t3
private theorem n2883_0_0j5 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t5
private theorem n2883_0_0j6 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2883_0_0v (fun _ => activeSpan124) n2883_0_0t6
private theorem n2883_0_0j7 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t7
private theorem n2883_0_0j8 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t8
private theorem n2883_0_0j9 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2883_0_0v (by simp) n2883_0_0t9
private theorem n2883_0_0j4 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2883_valid endpointValue2884_valid endpointPass2883_4
private theorem n2883_0_0j10 : SpanFeatureComponent (atomOwner ⟨2883,by decide⟩) 124 (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2883_valid endpointValue2884_valid endpointPass2883_10
theorem atomReplay2883 : Numerics.SpanFeatureBounds (atomOwner ⟨2883,by decide⟩) (atomSpan ⟨2883,by decide⟩) (atomLeft ⟨2883,by decide⟩) (atomRight ⟨2883,by decide⟩) := by
  have hs : atomSpan ⟨2883,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2883,by decide⟩ = (⟨5656816267,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2883,by decide⟩ = (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2883_0_0j0
  · exact n2883_0_0j1
  · exact n2883_0_0j2
  · exact n2883_0_0j3
  · exact n2883_0_0j4
  · exact n2883_0_0j5
  · exact n2883_0_0j6
  · exact n2883_0_0j7
  · exact n2883_0_0j8
  · exact n2883_0_0j9
  · exact n2883_0_0j10
private theorem n2884_0_0j0 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t0
private theorem n2884_0_0j1 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t1
private theorem n2884_0_0j2 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t2
private theorem n2884_0_0j3 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t3
private theorem n2884_0_0j5 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t5
private theorem n2884_0_0j6 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2884_0_0v (fun _ => activeSpan124) n2884_0_0t6
private theorem n2884_0_0j7 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t7
private theorem n2884_0_0j8 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t8
private theorem n2884_0_0j9 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2884_0_0v (by simp) n2884_0_0t9
private theorem n2884_0_0j4 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2884_valid endpointValue2885_valid endpointPass2884_4
private theorem n2884_0_0j10 : SpanFeatureComponent (atomOwner ⟨2884,by decide⟩) 124 (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) (⟨41903231,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2884_valid endpointValue2885_valid endpointPass2884_10
theorem atomReplay2884 : Numerics.SpanFeatureBounds (atomOwner ⟨2884,by decide⟩) (atomSpan ⟨2884,by decide⟩) (atomLeft ⟨2884,by decide⟩) (atomRight ⟨2884,by decide⟩) := by
  have hs : atomSpan ⟨2884,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2884,by decide⟩ = (⟨3535547723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2884,by decide⟩ = (⟨41903231,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2884_0_0j0
  · exact n2884_0_0j1
  · exact n2884_0_0j2
  · exact n2884_0_0j3
  · exact n2884_0_0j4
  · exact n2884_0_0j5
  · exact n2884_0_0j6
  · exact n2884_0_0j7
  · exact n2884_0_0j8
  · exact n2884_0_0j9
  · exact n2884_0_0j10
private theorem n2885_0_0j0 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t0
private theorem n2885_0_0j1 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t1
private theorem n2885_0_0j2 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t2
private theorem n2885_0_0j3 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t3
private theorem n2885_0_0j5 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t5
private theorem n2885_0_0j6 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2885_0_0v (fun _ => activeSpan124) n2885_0_0t6
private theorem n2885_0_0j7 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t7
private theorem n2885_0_0j8 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t8
private theorem n2885_0_0j9 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2885_0_0v (by simp) n2885_0_0t9
private theorem n2885_0_0j4 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2885_valid endpointValue2886_valid endpointPass2885_4
private theorem n2885_0_0j10 : SpanFeatureComponent (atomOwner ⟨2885,by decide⟩) 124 (⟨41903231,67108864,by decide,by decide⟩ : ℚ) (⟨441952793,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2885_valid endpointValue2886_valid endpointPass2885_10
theorem atomReplay2885 : Numerics.SpanFeatureBounds (atomOwner ⟨2885,by decide⟩) (atomSpan ⟨2885,by decide⟩) (atomLeft ⟨2885,by decide⟩) (atomRight ⟨2885,by decide⟩) := by
  have hs : atomSpan ⟨2885,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2885,by decide⟩ = (⟨41903231,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2885,by decide⟩ = (⟨441952793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2885_0_0j0
  · exact n2885_0_0j1
  · exact n2885_0_0j2
  · exact n2885_0_0j3
  · exact n2885_0_0j4
  · exact n2885_0_0j5
  · exact n2885_0_0j6
  · exact n2885_0_0j7
  · exact n2885_0_0j8
  · exact n2885_0_0j9
  · exact n2885_0_0j10
private theorem n2886_0_0j0 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t0
private theorem n2886_0_0j1 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t1
private theorem n2886_0_0j2 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t2
private theorem n2886_0_0j3 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t3
private theorem n2886_0_0j5 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t5
private theorem n2886_0_0j6 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2886_0_0v (fun _ => activeSpan124) n2886_0_0t6
private theorem n2886_0_0j7 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t7
private theorem n2886_0_0j8 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t8
private theorem n2886_0_0j9 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2886_0_0v (by simp) n2886_0_0t9
private theorem n2886_0_0j4 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2886_valid endpointValue2887_valid endpointPass2886_4
private theorem n2886_0_0j10 : SpanFeatureComponent (atomOwner ⟨2886,by decide⟩) 124 (⟨441952793,707788800,by decide,by decide⟩ : ℚ) (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2886_valid endpointValue2887_valid endpointPass2886_10
theorem atomReplay2886 : Numerics.SpanFeatureBounds (atomOwner ⟨2886,by decide⟩) (atomSpan ⟨2886,by decide⟩) (atomLeft ⟨2886,by decide⟩) (atomRight ⟨2886,by decide⟩) := by
  have hs : atomSpan ⟨2886,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2886,by decide⟩ = (⟨441952793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2886,by decide⟩ = (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2886_0_0j0
  · exact n2886_0_0j1
  · exact n2886_0_0j2
  · exact n2886_0_0j3
  · exact n2886_0_0j4
  · exact n2886_0_0j5
  · exact n2886_0_0j6
  · exact n2886_0_0j7
  · exact n2886_0_0j8
  · exact n2886_0_0j9
  · exact n2886_0_0j10
private theorem n2887_0_0j0 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t0
private theorem n2887_0_0j1 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t1
private theorem n2887_0_0j2 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t2
private theorem n2887_0_0j3 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t3
private theorem n2887_0_0j5 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t5
private theorem n2887_0_0j6 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2887_0_0v (fun _ => activeSpan124) n2887_0_0t6
private theorem n2887_0_0j7 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t7
private theorem n2887_0_0j8 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t8
private theorem n2887_0_0j9 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2887_0_0v (by simp) n2887_0_0t9
private theorem n2887_0_0j4 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2887_valid endpointValue2888_valid endpointPass2887_4
private theorem n2887_0_0j10 : SpanFeatureComponent (atomOwner ⟨2887,by decide⟩) 124 (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) (⟨26190343,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2887_valid endpointValue2888_valid endpointPass2887_10
theorem atomReplay2887 : Numerics.SpanFeatureBounds (atomOwner ⟨2887,by decide⟩) (atomSpan ⟨2887,by decide⟩) (atomLeft ⟨2887,by decide⟩) (atomRight ⟨2887,by decide⟩) := by
  have hs : atomSpan ⟨2887,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2887,by decide⟩ = (⟨28285275259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2887,by decide⟩ = (⟨26190343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2887_0_0j0
  · exact n2887_0_0j1
  · exact n2887_0_0j2
  · exact n2887_0_0j3
  · exact n2887_0_0j4
  · exact n2887_0_0j5
  · exact n2887_0_0j6
  · exact n2887_0_0j7
  · exact n2887_0_0j8
  · exact n2887_0_0j9
  · exact n2887_0_0j10
private theorem n2888_0_0j0 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t0
private theorem n2888_0_0j1 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t1
private theorem n2888_0_0j2 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t2
private theorem n2888_0_0j3 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t3
private theorem n2888_0_0j5 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t5
private theorem n2888_0_0j6 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2888_0_0v (fun _ => activeSpan124) n2888_0_0t6
private theorem n2888_0_0j7 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t7
private theorem n2888_0_0j8 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t8
private theorem n2888_0_0j9 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2888_0_0v (by simp) n2888_0_0t9
private theorem n2888_0_0j4 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2888_valid endpointValue2889_valid endpointPass2888_4
private theorem n2888_0_0j10 : SpanFeatureComponent (atomOwner ⟨2888,by decide⟩) 124 (⟨26190343,41943040,by decide,by decide⟩ : ℚ) (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2888_valid endpointValue2889_valid endpointPass2888_10
theorem atomReplay2888 : Numerics.SpanFeatureBounds (atomOwner ⟨2888,by decide⟩) (atomSpan ⟨2888,by decide⟩) (atomLeft ⟨2888,by decide⟩) (atomRight ⟨2888,by decide⟩) := by
  have hs : atomSpan ⟨2888,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2888,by decide⟩ = (⟨26190343,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2888,by decide⟩ = (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2888_0_0j0
  · exact n2888_0_0j1
  · exact n2888_0_0j2
  · exact n2888_0_0j3
  · exact n2888_0_0j4
  · exact n2888_0_0j5
  · exact n2888_0_0j6
  · exact n2888_0_0j7
  · exact n2888_0_0j8
  · exact n2888_0_0j9
  · exact n2888_0_0j10
private theorem n2889_0_0j0 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t0
private theorem n2889_0_0j1 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t1
private theorem n2889_0_0j2 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t2
private theorem n2889_0_0j3 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t3
private theorem n2889_0_0j5 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t5
private theorem n2889_0_0j6 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2889_0_0v (fun _ => activeSpan124) n2889_0_0t6
private theorem n2889_0_0j7 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t7
private theorem n2889_0_0j8 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t8
private theorem n2889_0_0j9 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2889_0_0v (by simp) n2889_0_0t9
private theorem n2889_0_0j4 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2889_valid endpointValue2890_valid endpointPass2889_4
private theorem n2889_0_0j10 : SpanFeatureComponent (atomOwner ⟨2889,by decide⟩) 124 (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) (⟨34529,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2889_valid endpointValue2890_valid endpointPass2889_10
theorem atomReplay2889 : Numerics.SpanFeatureBounds (atomOwner ⟨2889,by decide⟩) (atomSpan ⟨2889,by decide⟩) (atomLeft ⟨2889,by decide⟩) (atomRight ⟨2889,by decide⟩) := by
  have hs : atomSpan ⟨2889,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2889,by decide⟩ = (⟨28285864289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2889,by decide⟩ = (⟨34529,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2889_0_0j0
  · exact n2889_0_0j1
  · exact n2889_0_0j2
  · exact n2889_0_0j3
  · exact n2889_0_0j4
  · exact n2889_0_0j5
  · exact n2889_0_0j6
  · exact n2889_0_0j7
  · exact n2889_0_0j8
  · exact n2889_0_0j9
  · exact n2889_0_0j10
private theorem n2890_0_0j0 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t0
private theorem n2890_0_0j1 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t1
private theorem n2890_0_0j2 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t2
private theorem n2890_0_0j3 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t3
private theorem n2890_0_0j5 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t5
private theorem n2890_0_0j6 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2890_0_0v (fun _ => activeSpan124) n2890_0_0t6
private theorem n2890_0_0j7 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t7
private theorem n2890_0_0j8 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t8
private theorem n2890_0_0j9 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2890_0_0v (by simp) n2890_0_0t9
private theorem n2890_0_0j4 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2890_valid endpointValue2891_valid endpointPass2890_4
private theorem n2890_0_0j10 : SpanFeatureComponent (atomOwner ⟨2890,by decide⟩) 124 (⟨34529,55296,by decide,by decide⟩ : ℚ) (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2890_valid endpointValue2891_valid endpointPass2890_10
theorem atomReplay2890 : Numerics.SpanFeatureBounds (atomOwner ⟨2890,by decide⟩) (atomSpan ⟨2890,by decide⟩) (atomLeft ⟨2890,by decide⟩) (atomRight ⟨2890,by decide⟩) := by
  have hs : atomSpan ⟨2890,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2890,by decide⟩ = (⟨34529,55296,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2890,by decide⟩ = (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2890_0_0j0
  · exact n2890_0_0j1
  · exact n2890_0_0j2
  · exact n2890_0_0j3
  · exact n2890_0_0j4
  · exact n2890_0_0j5
  · exact n2890_0_0j6
  · exact n2890_0_0j7
  · exact n2890_0_0j8
  · exact n2890_0_0j9
  · exact n2890_0_0j10
private theorem n2891_0_0j0 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t0
private theorem n2891_0_0j1 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t1
private theorem n2891_0_0j2 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t2
private theorem n2891_0_0j3 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t3
private theorem n2891_0_0j5 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t5
private theorem n2891_0_0j6 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2891_0_0v (fun _ => activeSpan124) n2891_0_0t6
private theorem n2891_0_0j7 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t7
private theorem n2891_0_0j8 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t8
private theorem n2891_0_0j9 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2891_0_0v (by simp) n2891_0_0t9
private theorem n2891_0_0j4 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2891_valid endpointValue2892_valid endpointPass2891_4
private theorem n2891_0_0j10 : SpanFeatureComponent (atomOwner ⟨2891,by decide⟩) 124 (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2891_valid endpointValue2892_valid endpointPass2891_10
theorem atomReplay2891 : Numerics.SpanFeatureBounds (atomOwner ⟨2891,by decide⟩) (atomSpan ⟨2891,by decide⟩) (atomLeft ⟨2891,by decide⟩) (atomRight ⟨2891,by decide⟩) := by
  have hs : atomSpan ⟨2891,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2891,by decide⟩ = (⟨1047646221,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2891,by decide⟩ = (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2891_0_0j0
  · exact n2891_0_0j1
  · exact n2891_0_0j2
  · exact n2891_0_0j3
  · exact n2891_0_0j4
  · exact n2891_0_0j5
  · exact n2891_0_0j6
  · exact n2891_0_0j7
  · exact n2891_0_0j8
  · exact n2891_0_0j9
  · exact n2891_0_0j10
private theorem n2892_0_0j0 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t0
private theorem n2892_0_0j1 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t1
private theorem n2892_0_0j2 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t2
private theorem n2892_0_0j3 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t3
private theorem n2892_0_0j5 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t5
private theorem n2892_0_0j6 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2892_0_0v (fun _ => activeSpan124) n2892_0_0t6
private theorem n2892_0_0j7 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t7
private theorem n2892_0_0j8 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t8
private theorem n2892_0_0j9 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2892_0_0v (by simp) n2892_0_0t9
private theorem n2892_0_0j4 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2892_valid endpointValue2893_valid endpointPass2892_4
private theorem n2892_0_0j10 : SpanFeatureComponent (atomOwner ⟨2892,by decide⟩) 124 (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2892_valid endpointValue2893_valid endpointPass2892_10
theorem atomReplay2892 : Numerics.SpanFeatureBounds (atomOwner ⟨2892,by decide⟩) (atomSpan ⟨2892,by decide⟩) (atomLeft ⟨2892,by decide⟩) (atomRight ⟨2892,by decide⟩) := by
  have hs : atomSpan ⟨2892,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2892,by decide⟩ = (⟨3535842223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2892,by decide⟩ = (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2892_0_0j0
  · exact n2892_0_0j1
  · exact n2892_0_0j2
  · exact n2892_0_0j3
  · exact n2892_0_0j4
  · exact n2892_0_0j5
  · exact n2892_0_0j6
  · exact n2892_0_0j7
  · exact n2892_0_0j8
  · exact n2892_0_0j9
  · exact n2892_0_0j10
private theorem n2893_0_0j0 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t0
private theorem n2893_0_0j1 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t1
private theorem n2893_0_0j2 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t2
private theorem n2893_0_0j3 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t3
private theorem n2893_0_0j5 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t5
private theorem n2893_0_0j6 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2893_0_0v (fun _ => activeSpan124) n2893_0_0t6
private theorem n2893_0_0j7 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t7
private theorem n2893_0_0j8 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t8
private theorem n2893_0_0j9 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2893_0_0v (by simp) n2893_0_0t9
private theorem n2893_0_0j4 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2893_valid endpointValue2894_valid endpointPass2893_4
private theorem n2893_0_0j10 : SpanFeatureComponent (atomOwner ⟨2893,by decide⟩) 124 (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) (⟨16369973,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2893_valid endpointValue2894_valid endpointPass2893_10
theorem atomReplay2893 : Numerics.SpanFeatureBounds (atomOwner ⟨2893,by decide⟩) (atomSpan ⟨2893,by decide⟩) (atomLeft ⟨2893,by decide⟩) (atomRight ⟨2893,by decide⟩) := by
  have hs : atomSpan ⟨2893,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2893,by decide⟩ = (⟨5657405249,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2893,by decide⟩ = (⟨16369973,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2893_0_0j0
  · exact n2893_0_0j1
  · exact n2893_0_0j2
  · exact n2893_0_0j3
  · exact n2893_0_0j4
  · exact n2893_0_0j5
  · exact n2893_0_0j6
  · exact n2893_0_0j7
  · exact n2893_0_0j8
  · exact n2893_0_0j9
  · exact n2893_0_0j10
private theorem n2894_0_0j0 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t0
private theorem n2894_0_0j1 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t1
private theorem n2894_0_0j2 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t2
private theorem n2894_0_0j3 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t3
private theorem n2894_0_0j5 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t5
private theorem n2894_0_0j6 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2894_0_0v (fun _ => activeSpan124) n2894_0_0t6
private theorem n2894_0_0j7 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t7
private theorem n2894_0_0j8 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t8
private theorem n2894_0_0j9 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2894_0_0v (by simp) n2894_0_0t9
private theorem n2894_0_0j4 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2894_valid endpointValue2895_valid endpointPass2894_4
private theorem n2894_0_0j10 : SpanFeatureComponent (atomOwner ⟨2894,by decide⟩) 124 (⟨16369973,26214400,by decide,by decide⟩ : ℚ) (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2894_valid endpointValue2895_valid endpointPass2894_10
theorem atomReplay2894 : Numerics.SpanFeatureBounds (atomOwner ⟨2894,by decide⟩) (atomSpan ⟨2894,by decide⟩) (atomLeft ⟨2894,by decide⟩) (atomRight ⟨2894,by decide⟩) := by
  have hs : atomSpan ⟨2894,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2894,by decide⟩ = (⟨16369973,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2894,by decide⟩ = (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2894_0_0j0
  · exact n2894_0_0j1
  · exact n2894_0_0j2
  · exact n2894_0_0j3
  · exact n2894_0_0j4
  · exact n2894_0_0j5
  · exact n2894_0_0j6
  · exact n2894_0_0j7
  · exact n2894_0_0j8
  · exact n2894_0_0j9
  · exact n2894_0_0j10
private theorem n2895_0_0j0 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t0
private theorem n2895_0_0j1 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t1
private theorem n2895_0_0j2 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t2
private theorem n2895_0_0j3 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t3
private theorem n2895_0_0j5 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t5
private theorem n2895_0_0j6 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2895_0_0v (fun _ => activeSpan124) n2895_0_0t6
private theorem n2895_0_0j7 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t7
private theorem n2895_0_0j8 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t8
private theorem n2895_0_0j9 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2895_0_0v (by simp) n2895_0_0t9
private theorem n2895_0_0j4 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2895_valid endpointValue2896_valid endpointPass2895_4
private theorem n2895_0_0j10 : SpanFeatureComponent (atomOwner ⟨2895,by decide⟩) 124 (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2895_valid endpointValue2896_valid endpointPass2895_10
theorem atomReplay2895 : Numerics.SpanFeatureBounds (atomOwner ⟨2895,by decide⟩) (atomSpan ⟨2895,by decide⟩) (atomLeft ⟨2895,by decide⟩) (atomRight ⟨2895,by decide⟩) := by
  have hs : atomSpan ⟨2895,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2895,by decide⟩ = (⟨1131503963,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2895,by decide⟩ = (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2895_0_0j0
  · exact n2895_0_0j1
  · exact n2895_0_0j2
  · exact n2895_0_0j3
  · exact n2895_0_0j4
  · exact n2895_0_0j5
  · exact n2895_0_0j6
  · exact n2895_0_0j7
  · exact n2895_0_0j8
  · exact n2895_0_0j9
  · exact n2895_0_0j10
private theorem n2896_0_0j0 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t0
private theorem n2896_0_0j1 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t1
private theorem n2896_0_0j2 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t2
private theorem n2896_0_0j3 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t3
private theorem n2896_0_0j5 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t5
private theorem n2896_0_0j6 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2896_0_0v (fun _ => activeSpan124) n2896_0_0t6
private theorem n2896_0_0j7 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t7
private theorem n2896_0_0j8 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t8
private theorem n2896_0_0j9 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2896_0_0v (by simp) n2896_0_0t9
private theorem n2896_0_0j4 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2896_valid endpointValue2897_valid endpointPass2896_4
private theorem n2896_0_0j10 : SpanFeatureComponent (atomOwner ⟨2896,by decide⟩) 124 (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2896_valid endpointValue2897_valid endpointPass2896_10
theorem atomReplay2896 : Numerics.SpanFeatureBounds (atomOwner ⟨2896,by decide⟩) (atomSpan ⟨2896,by decide⟩) (atomLeft ⟨2896,by decide⟩) (atomRight ⟨2896,by decide⟩) := by
  have hs : atomSpan ⟨2896,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2896,by decide⟩ = (⟨3535985429,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2896,by decide⟩ = (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2896_0_0j0
  · exact n2896_0_0j1
  · exact n2896_0_0j2
  · exact n2896_0_0j3
  · exact n2896_0_0j4
  · exact n2896_0_0j5
  · exact n2896_0_0j6
  · exact n2896_0_0j7
  · exact n2896_0_0j8
  · exact n2896_0_0j9
  · exact n2896_0_0j10
private theorem n2897_0_0j0 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t0
private theorem n2897_0_0j1 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t1
private theorem n2897_0_0j2 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t2
private theorem n2897_0_0j3 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t3
private theorem n2897_0_0j5 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t5
private theorem n2897_0_0j6 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2897_0_0v (fun _ => activeSpan124) n2897_0_0t6
private theorem n2897_0_0j7 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t7
private theorem n2897_0_0j8 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t8
private theorem n2897_0_0j9 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2897_0_0v (by simp) n2897_0_0t9
private theorem n2897_0_0j4 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2897_valid endpointValue2898_valid endpointPass2897_4
private theorem n2897_0_0j10 : SpanFeatureComponent (atomOwner ⟨2897,by decide⟩) 124 (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) (⟨2210035,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2897_valid endpointValue2898_valid endpointPass2897_10
theorem atomReplay2897 : Numerics.SpanFeatureBounds (atomOwner ⟨2897,by decide⟩) (atomSpan ⟨2897,by decide⟩) (atomLeft ⟨2897,by decide⟩) (atomRight ⟨2897,by decide⟩) := by
  have hs : atomSpan ⟨2897,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2897,by decide⟩ = (⟨1047709867,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2897,by decide⟩ = (⟨2210035,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2897_0_0j0
  · exact n2897_0_0j1
  · exact n2897_0_0j2
  · exact n2897_0_0j3
  · exact n2897_0_0j4
  · exact n2897_0_0j5
  · exact n2897_0_0j6
  · exact n2897_0_0j7
  · exact n2897_0_0j8
  · exact n2897_0_0j9
  · exact n2897_0_0j10
private theorem n2898_0_0j0 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t0
private theorem n2898_0_0j1 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t1
private theorem n2898_0_0j2 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t2
private theorem n2898_0_0j3 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t3
private theorem n2898_0_0j5 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t5
private theorem n2898_0_0j6 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2898_0_0v (fun _ => activeSpan124) n2898_0_0t6
private theorem n2898_0_0j7 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t7
private theorem n2898_0_0j8 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t8
private theorem n2898_0_0j9 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2898_0_0v (by simp) n2898_0_0t9
private theorem n2898_0_0j4 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2898_valid endpointValue2899_valid endpointPass2898_4
private theorem n2898_0_0j10 : SpanFeatureComponent (atomOwner ⟨2898,by decide⟩) 124 (⟨2210035,3538944,by decide,by decide⟩ : ℚ) (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2898_valid endpointValue2899_valid endpointPass2898_10
theorem atomReplay2898 : Numerics.SpanFeatureBounds (atomOwner ⟨2898,by decide⟩) (atomSpan ⟨2898,by decide⟩) (atomLeft ⟨2898,by decide⟩) (atomRight ⟨2898,by decide⟩) := by
  have hs : atomSpan ⟨2898,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2898,by decide⟩ = (⟨2210035,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2898,by decide⟩ = (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2898_0_0j0
  · exact n2898_0_0j1
  · exact n2898_0_0j2
  · exact n2898_0_0j3
  · exact n2898_0_0j4
  · exact n2898_0_0j5
  · exact n2898_0_0j6
  · exact n2898_0_0j7
  · exact n2898_0_0j8
  · exact n2898_0_0j9
  · exact n2898_0_0j10
private theorem n2899_0_0j0 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t0
private theorem n2899_0_0j1 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t1
private theorem n2899_0_0j2 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t2
private theorem n2899_0_0j3 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t3
private theorem n2899_0_0j5 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t5
private theorem n2899_0_0j6 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2899_0_0v (fun _ => activeSpan124) n2899_0_0t6
private theorem n2899_0_0j7 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t7
private theorem n2899_0_0j8 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t8
private theorem n2899_0_0j9 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2899_0_0v (by simp) n2899_0_0t9
private theorem n2899_0_0j4 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2899_valid endpointValue2900_valid endpointPass2899_4
private theorem n2899_0_0j10 : SpanFeatureComponent (atomOwner ⟨2899,by decide⟩) 124 (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) (⟨5238705,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2899_valid endpointValue2900_valid endpointPass2899_10
theorem atomReplay2899 : Numerics.SpanFeatureBounds (atomOwner ⟨2899,by decide⟩) (atomSpan ⟨2899,by decide⟩) (atomLeft ⟨2899,by decide⟩) (atomRight ⟨2899,by decide⟩) := by
  have hs : atomSpan ⟨2899,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2899,by decide⟩ = (⟨28288728199,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2899,by decide⟩ = (⟨5238705,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2899_0_0j0
  · exact n2899_0_0j1
  · exact n2899_0_0j2
  · exact n2899_0_0j3
  · exact n2899_0_0j4
  · exact n2899_0_0j5
  · exact n2899_0_0j6
  · exact n2899_0_0j7
  · exact n2899_0_0j8
  · exact n2899_0_0j9
  · exact n2899_0_0j10
private theorem n2900_0_0j0 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t0
private theorem n2900_0_0j1 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t1
private theorem n2900_0_0j2 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t2
private theorem n2900_0_0j3 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t3
private theorem n2900_0_0j5 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t5
private theorem n2900_0_0j6 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2900_0_0v (fun _ => activeSpan124) n2900_0_0t6
private theorem n2900_0_0j7 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t7
private theorem n2900_0_0j8 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t8
private theorem n2900_0_0j9 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2900_0_0v (by simp) n2900_0_0t9
private theorem n2900_0_0j4 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2900_valid endpointValue2901_valid endpointPass2900_4
private theorem n2900_0_0j10 : SpanFeatureComponent (atomOwner ⟨2900,by decide⟩) 124 (⟨5238705,8388608,by decide,by decide⟩ : ℚ) (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2900_valid endpointValue2901_valid endpointPass2900_10
theorem atomReplay2900 : Numerics.SpanFeatureBounds (atomOwner ⟨2900,by decide⟩) (atomSpan ⟨2900,by decide⟩) (atomLeft ⟨2900,by decide⟩) (atomRight ⟨2900,by decide⟩) := by
  have hs : atomSpan ⟨2900,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2900,by decide⟩ = (⟨5238705,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2900,by decide⟩ = (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2900_0_0j0
  · exact n2900_0_0j1
  · exact n2900_0_0j2
  · exact n2900_0_0j3
  · exact n2900_0_0j4
  · exact n2900_0_0j5
  · exact n2900_0_0j6
  · exact n2900_0_0j7
  · exact n2900_0_0j8
  · exact n2900_0_0j9
  · exact n2900_0_0j10
private theorem n2901_0_0j0 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t0
private theorem n2901_0_0j1 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t1
private theorem n2901_0_0j2 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t2
private theorem n2901_0_0j3 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t3
private theorem n2901_0_0j5 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t5
private theorem n2901_0_0j6 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2901_0_0v (fun _ => activeSpan124) n2901_0_0t6
private theorem n2901_0_0j7 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t7
private theorem n2901_0_0j8 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t8
private theorem n2901_0_0j9 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2901_0_0v (by simp) n2901_0_0t9
private theorem n2901_0_0j4 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2901_valid endpointValue2902_valid endpointPass2901_4
private theorem n2901_0_0j10 : SpanFeatureComponent (atomOwner ⟨2901,by decide⟩) 124 (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) (⟨442024381,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2901_valid endpointValue2902_valid endpointPass2901_10
theorem atomReplay2901 : Numerics.SpanFeatureBounds (atomOwner ⟨2901,by decide⟩) (atomSpan ⟨2901,by decide⟩) (atomLeft ⟨2901,by decide⟩) (atomRight ⟨2901,by decide⟩) := by
  have hs : atomSpan ⟨2901,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2901,by decide⟩ = (⟨28289284397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2901,by decide⟩ = (⟨442024381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2901_0_0j0
  · exact n2901_0_0j1
  · exact n2901_0_0j2
  · exact n2901_0_0j3
  · exact n2901_0_0j4
  · exact n2901_0_0j5
  · exact n2901_0_0j6
  · exact n2901_0_0j7
  · exact n2901_0_0j8
  · exact n2901_0_0j9
  · exact n2901_0_0j10
private theorem n2902_0_0j0 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t0
private theorem n2902_0_0j1 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t1
private theorem n2902_0_0j2 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t2
private theorem n2902_0_0j3 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t3
private theorem n2902_0_0j5 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t5
private theorem n2902_0_0j6 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2902_0_0v (fun _ => activeSpan124) n2902_0_0t6
private theorem n2902_0_0j7 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t7
private theorem n2902_0_0j8 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t8
private theorem n2902_0_0j9 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2902_0_0v (by simp) n2902_0_0t9
private theorem n2902_0_0j4 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2902_valid endpointValue2903_valid endpointPass2902_4
private theorem n2902_0_0j10 : SpanFeatureComponent (atomOwner ⟨2902,by decide⟩) 124 (⟨442024381,707788800,by decide,by decide⟩ : ℚ) (⟨209554333,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2902_valid endpointValue2903_valid endpointPass2902_10
theorem atomReplay2902 : Numerics.SpanFeatureBounds (atomOwner ⟨2902,by decide⟩) (atomSpan ⟨2902,by decide⟩) (atomLeft ⟨2902,by decide⟩) (atomRight ⟨2902,by decide⟩) := by
  have hs : atomSpan ⟨2902,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2902,by decide⟩ = (⟨442024381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2902,by decide⟩ = (⟨209554333,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2902_0_0j0
  · exact n2902_0_0j1
  · exact n2902_0_0j2
  · exact n2902_0_0j3
  · exact n2902_0_0j4
  · exact n2902_0_0j5
  · exact n2902_0_0j6
  · exact n2902_0_0j7
  · exact n2902_0_0j8
  · exact n2902_0_0j9
  · exact n2902_0_0j10
private theorem n2903_0_0j0 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t0
private theorem n2903_0_0j1 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t1
private theorem n2903_0_0j2 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t2
private theorem n2903_0_0j3 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t3
private theorem n2903_0_0j5 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t5
private theorem n2903_0_0j6 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2903_0_0v (fun _ => activeSpan124) n2903_0_0t6
private theorem n2903_0_0j7 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t7
private theorem n2903_0_0j8 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t8
private theorem n2903_0_0j9 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2903_0_0v (by simp) n2903_0_0t9
private theorem n2903_0_0j4 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2903_valid endpointValue2904_valid endpointPass2903_4
private theorem n2903_0_0j10 : SpanFeatureComponent (atomOwner ⟨2903,by decide⟩) 124 (⟨209554333,335544320,by decide,by decide⟩ : ℚ) (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2903_valid endpointValue2904_valid endpointPass2903_10
theorem atomReplay2903 : Numerics.SpanFeatureBounds (atomOwner ⟨2903,by decide⟩) (atomSpan ⟨2903,by decide⟩) (atomLeft ⟨2903,by decide⟩) (atomRight ⟨2903,by decide⟩) := by
  have hs : atomSpan ⟨2903,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2903,by decide⟩ = (⟨209554333,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2903,by decide⟩ = (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2903_0_0j0
  · exact n2903_0_0j1
  · exact n2903_0_0j2
  · exact n2903_0_0j3
  · exact n2903_0_0j4
  · exact n2903_0_0j5
  · exact n2903_0_0j6
  · exact n2903_0_0j7
  · exact n2903_0_0j8
  · exact n2903_0_0j9
  · exact n2903_0_0j10
private theorem n2904_0_0j0 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t0
private theorem n2904_0_0j1 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t1
private theorem n2904_0_0j2 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t2
private theorem n2904_0_0j3 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t3
private theorem n2904_0_0j5 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t5
private theorem n2904_0_0j6 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2904_0_0v (fun _ => activeSpan124) n2904_0_0t6
private theorem n2904_0_0j7 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t7
private theorem n2904_0_0j8 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t8
private theorem n2904_0_0j9 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2904_0_0v (by simp) n2904_0_0t9
private theorem n2904_0_0j4 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2904_valid endpointValue2905_valid endpointPass2904_4
private theorem n2904_0_0j10 : SpanFeatureComponent (atomOwner ⟨2904,by decide⟩) 124 (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2904_valid endpointValue2905_valid endpointPass2904_10
theorem atomReplay2904 : Numerics.SpanFeatureBounds (atomOwner ⟨2904,by decide⟩) (atomSpan ⟨2904,by decide⟩) (atomLeft ⟨2904,by decide⟩) (atomRight ⟨2904,by decide⟩) := by
  have hs : atomSpan ⟨2904,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2904,by decide⟩ = (⟨3536263513,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2904,by decide⟩ = (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2904_0_0j0
  · exact n2904_0_0j1
  · exact n2904_0_0j2
  · exact n2904_0_0j3
  · exact n2904_0_0j4
  · exact n2904_0_0j5
  · exact n2904_0_0j6
  · exact n2904_0_0j7
  · exact n2904_0_0j8
  · exact n2904_0_0j9
  · exact n2904_0_0j10
private theorem n2905_0_0j0 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t0
private theorem n2905_0_0j1 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t1
private theorem n2905_0_0j2 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t2
private theorem n2905_0_0j3 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t3
private theorem n2905_0_0j5 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t5
private theorem n2905_0_0j6 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2905_0_0v (fun _ => activeSpan124) n2905_0_0t6
private theorem n2905_0_0j7 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t7
private theorem n2905_0_0j8 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t8
private theorem n2905_0_0j9 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2905_0_0v (by simp) n2905_0_0t9
private theorem n2905_0_0j4 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2905_valid endpointValue2906_valid endpointPass2905_4
private theorem n2905_0_0j10 : SpanFeatureComponent (atomOwner ⟨2905,by decide⟩) 124 (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) (⟨255811,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2905_valid endpointValue2906_valid endpointPass2905_10
theorem atomReplay2905 : Numerics.SpanFeatureBounds (atomOwner ⟨2905,by decide⟩) (atomSpan ⟨2905,by decide⟩) (atomLeft ⟨2905,by decide⟩) (atomRight ⟨2905,by decide⟩) := by
  have hs : atomSpan ⟨2905,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2905,by decide⟩ = (⟨1131615193,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2905,by decide⟩ = (⟨255811,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2905_0_0j0
  · exact n2905_0_0j1
  · exact n2905_0_0j2
  · exact n2905_0_0j3
  · exact n2905_0_0j4
  · exact n2905_0_0j5
  · exact n2905_0_0j6
  · exact n2905_0_0j7
  · exact n2905_0_0j8
  · exact n2905_0_0j9
  · exact n2905_0_0j10
private theorem n2906_0_0j0 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t0
private theorem n2906_0_0j1 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t1
private theorem n2906_0_0j2 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t2
private theorem n2906_0_0j3 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t3
private theorem n2906_0_0j5 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t5
private theorem n2906_0_0j6 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2906_0_0v (fun _ => activeSpan124) n2906_0_0t6
private theorem n2906_0_0j7 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t7
private theorem n2906_0_0j8 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t8
private theorem n2906_0_0j9 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2906_0_0v (by simp) n2906_0_0t9
private theorem n2906_0_0j4 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2906_valid endpointValue2907_valid endpointPass2906_4
private theorem n2906_0_0j10 : SpanFeatureComponent (atomOwner ⟨2906,by decide⟩) 124 (⟨255811,409600,by decide,by decide⟩ : ℚ) (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2906_valid endpointValue2907_valid endpointPass2906_10
theorem atomReplay2906 : Numerics.SpanFeatureBounds (atomOwner ⟨2906,by decide⟩) (atomSpan ⟨2906,by decide⟩) (atomLeft ⟨2906,by decide⟩) (atomRight ⟨2906,by decide⟩) := by
  have hs : atomSpan ⟨2906,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2906,by decide⟩ = (⟨255811,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2906,by decide⟩ = (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2906_0_0j0
  · exact n2906_0_0j1
  · exact n2906_0_0j2
  · exact n2906_0_0j3
  · exact n2906_0_0j4
  · exact n2906_0_0j5
  · exact n2906_0_0j6
  · exact n2906_0_0j7
  · exact n2906_0_0j8
  · exact n2906_0_0j9
  · exact n2906_0_0j10
private theorem n2907_0_0j0 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t0
private theorem n2907_0_0j1 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t1
private theorem n2907_0_0j2 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t2
private theorem n2907_0_0j3 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t3
private theorem n2907_0_0j5 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t5
private theorem n2907_0_0j6 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2907_0_0v (fun _ => activeSpan124) n2907_0_0t6
private theorem n2907_0_0j7 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t7
private theorem n2907_0_0j8 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t8
private theorem n2907_0_0j9 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2907_0_0v (by simp) n2907_0_0t9
private theorem n2907_0_0j4 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2907_valid endpointValue2908_valid endpointPass2907_4
private theorem n2907_0_0j10 : SpanFeatureComponent (atomOwner ⟨2907,by decide⟩) 124 (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2907_valid endpointValue2908_valid endpointPass2907_10
theorem atomReplay2907 : Numerics.SpanFeatureBounds (atomOwner ⟨2907,by decide⟩) (atomSpan ⟨2907,by decide⟩) (atomLeft ⟨2907,by decide⟩) (atomRight ⟨2907,by decide⟩) := by
  have hs : atomSpan ⟨2907,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2907,by decide⟩ = (⟨28290918959,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2907,by decide⟩ = (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2907_0_0j0
  · exact n2907_0_0j1
  · exact n2907_0_0j2
  · exact n2907_0_0j3
  · exact n2907_0_0j4
  · exact n2907_0_0j5
  · exact n2907_0_0j6
  · exact n2907_0_0j7
  · exact n2907_0_0j8
  · exact n2907_0_0j9
  · exact n2907_0_0j10
private theorem n2908_0_0j0 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t0
private theorem n2908_0_0j1 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t1
private theorem n2908_0_0j2 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t2
private theorem n2908_0_0j3 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t3
private theorem n2908_0_0j5 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t5
private theorem n2908_0_0j6 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2908_0_0v (fun _ => activeSpan124) n2908_0_0t6
private theorem n2908_0_0j7 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t7
private theorem n2908_0_0j8 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t8
private theorem n2908_0_0j9 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2908_0_0v (by simp) n2908_0_0t9
private theorem n2908_0_0j4 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2908_valid endpointValue2909_valid endpointPass2908_4
private theorem n2908_0_0j10 : SpanFeatureComponent (atomOwner ⟨2908,by decide⟩) 124 (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2908_valid endpointValue2909_valid endpointPass2908_10
theorem atomReplay2908 : Numerics.SpanFeatureBounds (atomOwner ⟨2908,by decide⟩) (atomSpan ⟨2908,by decide⟩) (atomLeft ⟨2908,by decide⟩) (atomRight ⟨2908,by decide⟩) := by
  have hs : atomSpan ⟨2908,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2908,by decide⟩ = (⟨707279659,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2908,by decide⟩ = (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2908_0_0j0
  · exact n2908_0_0j1
  · exact n2908_0_0j2
  · exact n2908_0_0j3
  · exact n2908_0_0j4
  · exact n2908_0_0j5
  · exact n2908_0_0j6
  · exact n2908_0_0j7
  · exact n2908_0_0j8
  · exact n2908_0_0j9
  · exact n2908_0_0j10
private theorem n2909_0_0j0 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t0
private theorem n2909_0_0j1 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t1
private theorem n2909_0_0j2 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t2
private theorem n2909_0_0j3 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t3
private theorem n2909_0_0j5 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t5
private theorem n2909_0_0j6 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2909_0_0v (fun _ => activeSpan124) n2909_0_0t6
private theorem n2909_0_0j7 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t7
private theorem n2909_0_0j8 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t8
private theorem n2909_0_0j9 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2909_0_0v (by simp) n2909_0_0t9
private theorem n2909_0_0j4 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2909_valid endpointValue2910_valid endpointPass2909_4
private theorem n2909_0_0j10 : SpanFeatureComponent (atomOwner ⟨2909,by decide⟩) 124 (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) (⟨17682323,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2909_valid endpointValue2910_valid endpointPass2909_10
theorem atomReplay2909 : Numerics.SpanFeatureBounds (atomOwner ⟨2909,by decide⟩) (atomSpan ⟨2909,by decide⟩) (atomLeft ⟨2909,by decide⟩) (atomRight ⟨2909,by decide⟩) := by
  have hs : atomSpan ⟨2909,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2909,by decide⟩ = (⟨1047831567,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2909,by decide⟩ = (⟨17682323,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2909_0_0j0
  · exact n2909_0_0j1
  · exact n2909_0_0j2
  · exact n2909_0_0j3
  · exact n2909_0_0j4
  · exact n2909_0_0j5
  · exact n2909_0_0j6
  · exact n2909_0_0j7
  · exact n2909_0_0j8
  · exact n2909_0_0j9
  · exact n2909_0_0j10
private theorem n2910_0_0j0 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t0
private theorem n2910_0_0j1 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t1
private theorem n2910_0_0j2 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t2
private theorem n2910_0_0j3 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t3
private theorem n2910_0_0j5 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t5
private theorem n2910_0_0j6 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2910_0_0v (fun _ => activeSpan124) n2910_0_0t6
private theorem n2910_0_0j7 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t7
private theorem n2910_0_0j8 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t8
private theorem n2910_0_0j9 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2910_0_0v (by simp) n2910_0_0t9
private theorem n2910_0_0j4 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2910_valid endpointValue2911_valid endpointPass2910_4
private theorem n2910_0_0j10 : SpanFeatureComponent (atomOwner ⟨2910,by decide⟩) 124 (⟨17682323,28311552,by decide,by decide⟩ : ℚ) (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2910_valid endpointValue2911_valid endpointPass2910_10
theorem atomReplay2910 : Numerics.SpanFeatureBounds (atomOwner ⟨2910,by decide⟩) (atomSpan ⟨2910,by decide⟩) (atomLeft ⟨2910,by decide⟩) (atomRight ⟨2910,by decide⟩) := by
  have hs : atomSpan ⟨2910,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2910,by decide⟩ = (⟨17682323,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2910,by decide⟩ = (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2910_0_0j0
  · exact n2910_0_0j1
  · exact n2910_0_0j2
  · exact n2910_0_0j3
  · exact n2910_0_0j4
  · exact n2910_0_0j5
  · exact n2910_0_0j6
  · exact n2910_0_0j7
  · exact n2910_0_0j8
  · exact n2910_0_0j9
  · exact n2910_0_0j10
private theorem n2911_0_0j0 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t0
private theorem n2911_0_0j1 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t1
private theorem n2911_0_0j2 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t2
private theorem n2911_0_0j3 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t3
private theorem n2911_0_0j5 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t5
private theorem n2911_0_0j6 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2911_0_0v (fun _ => activeSpan124) n2911_0_0t6
private theorem n2911_0_0j7 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t7
private theorem n2911_0_0j8 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t8
private theorem n2911_0_0j9 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2911_0_0v (by simp) n2911_0_0t9
private theorem n2911_0_0j4 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2911_valid endpointValue2912_valid endpointPass2911_4
private theorem n2911_0_0j10 : SpanFeatureComponent (atomOwner ⟨2911,by decide⟩) 124 (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) (⟨130982599,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2911_valid endpointValue2912_valid endpointPass2911_10
theorem atomReplay2911 : Numerics.SpanFeatureBounds (atomOwner ⟨2911,by decide⟩) (atomSpan ⟨2911,by decide⟩) (atomLeft ⟨2911,by decide⟩) (atomRight ⟨2911,by decide⟩) := by
  have hs : atomSpan ⟨2911,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2911,by decide⟩ = (⟨28291979827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2911,by decide⟩ = (⟨130982599,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2911_0_0j0
  · exact n2911_0_0j1
  · exact n2911_0_0j2
  · exact n2911_0_0j3
  · exact n2911_0_0j4
  · exact n2911_0_0j5
  · exact n2911_0_0j6
  · exact n2911_0_0j7
  · exact n2911_0_0j8
  · exact n2911_0_0j9
  · exact n2911_0_0j10

theorem replayPart90 : CoversIndices AtomReplayed 2880 2912 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2880 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2880
  · intro h
    exact atomReplay2881
  · intro h
    exact atomReplay2882
  · intro h
    exact atomReplay2883
  · intro h
    exact atomReplay2884
  · intro h
    exact atomReplay2885
  · intro h
    exact atomReplay2886
  · intro h
    exact atomReplay2887
  · intro h
    exact atomReplay2888
  · intro h
    exact atomReplay2889
  · intro h
    exact atomReplay2890
  · intro h
    exact atomReplay2891
  · intro h
    exact atomReplay2892
  · intro h
    exact atomReplay2893
  · intro h
    exact atomReplay2894
  · intro h
    exact atomReplay2895
  · intro h
    exact atomReplay2896
  · intro h
    exact atomReplay2897
  · intro h
    exact atomReplay2898
  · intro h
    exact atomReplay2899
  · intro h
    exact atomReplay2900
  · intro h
    exact atomReplay2901
  · intro h
    exact atomReplay2902
  · intro h
    exact atomReplay2903
  · intro h
    exact atomReplay2904
  · intro h
    exact atomReplay2905
  · intro h
    exact atomReplay2906
  · intro h
    exact atomReplay2907
  · intro h
    exact atomReplay2908
  · intro h
    exact atomReplay2909
  · intro h
    exact atomReplay2910
  · intro h
    exact atomReplay2911
end Frankl.CertificateFeature
