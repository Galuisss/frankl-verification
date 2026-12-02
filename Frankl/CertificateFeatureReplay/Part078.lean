import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part078
import Frankl.CertificateFeatureReplay.Part076
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2496_0_0j0 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t0
private theorem n2496_0_0j1 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t1
private theorem n2496_0_0j2 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t2
private theorem n2496_0_0j3 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t3
private theorem n2496_0_0j5 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t5
private theorem n2496_0_0j6 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2496_0_0v (fun _ => activeSpan124) n2496_0_0t6
private theorem n2496_0_0j7 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t7
private theorem n2496_0_0j8 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t8
private theorem n2496_0_0j9 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2496_0_0v (by simp) n2496_0_0t9
private theorem n2496_0_0j4 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2496_valid endpointValue2497_valid endpointPass2496_4
private theorem n2496_0_0j10 : SpanFeatureComponent (atomOwner ⟨2496,by decide⟩) 124 (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) (⟨16275759,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2496_valid endpointValue2497_valid endpointPass2496_10
theorem atomReplay2496 : Numerics.SpanFeatureBounds (atomOwner ⟨2496,by decide⟩) (atomSpan ⟨2496,by decide⟩) (atomLeft ⟨2496,by decide⟩) (atomRight ⟨2496,by decide⟩) := by
  have hs : atomSpan ⟨2496,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2496,by decide⟩ = (⟨3515477923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2496,by decide⟩ = (⟨16275759,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2496_0_0j0
  · exact n2496_0_0j1
  · exact n2496_0_0j2
  · exact n2496_0_0j3
  · exact n2496_0_0j4
  · exact n2496_0_0j5
  · exact n2496_0_0j6
  · exact n2496_0_0j7
  · exact n2496_0_0j8
  · exact n2496_0_0j9
  · exact n2496_0_0j10
private theorem n2497_0_0j0 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t0
private theorem n2497_0_0j1 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t1
private theorem n2497_0_0j2 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t2
private theorem n2497_0_0j3 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t3
private theorem n2497_0_0j5 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t5
private theorem n2497_0_0j6 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2497_0_0v (fun _ => activeSpan124) n2497_0_0t6
private theorem n2497_0_0j7 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t7
private theorem n2497_0_0j8 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t8
private theorem n2497_0_0j9 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2497_0_0v (by simp) n2497_0_0t9
private theorem n2497_0_0j4 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2497_valid endpointValue2498_valid endpointPass2497_4
private theorem n2497_0_0j10 : SpanFeatureComponent (atomOwner ⟨2497,by decide⟩) 124 (⟨16275759,26214400,by decide,by decide⟩ : ℚ) (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2497_valid endpointValue2498_valid endpointPass2497_10
theorem atomReplay2497 : Numerics.SpanFeatureBounds (atomOwner ⟨2497,by decide⟩) (atomSpan ⟨2497,by decide⟩) (atomLeft ⟨2497,by decide⟩) (atomRight ⟨2497,by decide⟩) := by
  have hs : atomSpan ⟨2497,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2497,by decide⟩ = (⟨16275759,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2497,by decide⟩ = (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2497_0_0j0
  · exact n2497_0_0j1
  · exact n2497_0_0j2
  · exact n2497_0_0j3
  · exact n2497_0_0j4
  · exact n2497_0_0j5
  · exact n2497_0_0j6
  · exact n2497_0_0j7
  · exact n2497_0_0j8
  · exact n2497_0_0j9
  · exact n2497_0_0j10
private theorem n2498_0_0j0 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t0
private theorem n2498_0_0j1 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t1
private theorem n2498_0_0j2 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t2
private theorem n2498_0_0j3 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t3
private theorem n2498_0_0j5 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t5
private theorem n2498_0_0j6 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2498_0_0v (fun _ => activeSpan124) n2498_0_0t6
private theorem n2498_0_0j7 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t7
private theorem n2498_0_0j8 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t8
private theorem n2498_0_0j9 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2498_0_0v (by simp) n2498_0_0t9
private theorem n2498_0_0j4 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2498_valid endpointValue2499_valid endpointPass2498_4
private theorem n2498_0_0j10 : SpanFeatureComponent (atomOwner ⟨2498,by decide⟩) 124 (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) (⟨274667,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2498_valid endpointValue2499_valid endpointPass2498_10
theorem atomReplay2498 : Numerics.SpanFeatureBounds (atomOwner ⟨2498,by decide⟩) (atomSpan ⟨2498,by decide⟩) (atomLeft ⟨2498,by decide⟩) (atomRight ⟨2498,by decide⟩) := by
  have hs : atomSpan ⟨2498,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2498,by decide⟩ = (⟨703130101,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2498,by decide⟩ = (⟨274667,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2498_0_0j0
  · exact n2498_0_0j1
  · exact n2498_0_0j2
  · exact n2498_0_0j3
  · exact n2498_0_0j4
  · exact n2498_0_0j5
  · exact n2498_0_0j6
  · exact n2498_0_0j7
  · exact n2498_0_0j8
  · exact n2498_0_0j9
  · exact n2498_0_0j10
private theorem n2499_0_0j0 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t0
private theorem n2499_0_0j1 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t1
private theorem n2499_0_0j2 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t2
private theorem n2499_0_0j3 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t3
private theorem n2499_0_0j5 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t5
private theorem n2499_0_0j6 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2499_0_0v (fun _ => activeSpan124) n2499_0_0t6
private theorem n2499_0_0j7 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t7
private theorem n2499_0_0j8 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t8
private theorem n2499_0_0j9 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2499_0_0v (by simp) n2499_0_0t9
private theorem n2499_0_0j4 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2499_valid endpointValue2500_valid endpointPass2499_4
private theorem n2499_0_0j10 : SpanFeatureComponent (atomOwner ⟨2499,by decide⟩) 124 (⟨274667,442368,by decide,by decide⟩ : ℚ) (⟨130215749,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2499_valid endpointValue2500_valid endpointPass2499_10
theorem atomReplay2499 : Numerics.SpanFeatureBounds (atomOwner ⟨2499,by decide⟩) (atomSpan ⟨2499,by decide⟩) (atomLeft ⟨2499,by decide⟩) (atomRight ⟨2499,by decide⟩) := by
  have hs : atomSpan ⟨2499,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2499,by decide⟩ = (⟨274667,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2499,by decide⟩ = (⟨130215749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2499_0_0j0
  · exact n2499_0_0j1
  · exact n2499_0_0j2
  · exact n2499_0_0j3
  · exact n2499_0_0j4
  · exact n2499_0_0j5
  · exact n2499_0_0j6
  · exact n2499_0_0j7
  · exact n2499_0_0j8
  · exact n2499_0_0j9
  · exact n2499_0_0j10
private theorem n2500_0_0j0 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t0
private theorem n2500_0_0j1 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t1
private theorem n2500_0_0j2 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t2
private theorem n2500_0_0j3 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t3
private theorem n2500_0_0j5 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t5
private theorem n2500_0_0j6 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2500_0_0v (fun _ => activeSpan124) n2500_0_0t6
private theorem n2500_0_0j7 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t7
private theorem n2500_0_0j8 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t8
private theorem n2500_0_0j9 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2500_0_0v (by simp) n2500_0_0t9
private theorem n2500_0_0j4 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2500_valid endpointValue2501_valid endpointPass2500_4
private theorem n2500_0_0j10 : SpanFeatureComponent (atomOwner ⟨2500,by decide⟩) 124 (⟨130215749,209715200,by decide,by decide⟩ : ℚ) (⟨439489171,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2500_valid endpointValue2501_valid endpointPass2500_10
theorem atomReplay2500 : Numerics.SpanFeatureBounds (atomOwner ⟨2500,by decide⟩) (atomSpan ⟨2500,by decide⟩) (atomLeft ⟨2500,by decide⟩) (atomRight ⟨2500,by decide⟩) := by
  have hs : atomSpan ⟨2500,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2500,by decide⟩ = (⟨130215749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2500,by decide⟩ = (⟨439489171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2500_0_0j0
  · exact n2500_0_0j1
  · exact n2500_0_0j2
  · exact n2500_0_0j3
  · exact n2500_0_0j4
  · exact n2500_0_0j5
  · exact n2500_0_0j6
  · exact n2500_0_0j7
  · exact n2500_0_0j8
  · exact n2500_0_0j9
  · exact n2500_0_0j10
private theorem n2501_0_0j0 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t0
private theorem n2501_0_0j1 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t1
private theorem n2501_0_0j2 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t2
private theorem n2501_0_0j3 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t3
private theorem n2501_0_0j5 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t5
private theorem n2501_0_0j6 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2501_0_0v (fun _ => activeSpan124) n2501_0_0t6
private theorem n2501_0_0j7 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t7
private theorem n2501_0_0j8 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t8
private theorem n2501_0_0j9 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2501_0_0v (by simp) n2501_0_0t9
private theorem n2501_0_0j4 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2501_valid endpointValue2502_valid endpointPass2501_4
private theorem n2501_0_0j10 : SpanFeatureComponent (atomOwner ⟨2501,by decide⟩) 124 (⟨439489171,707788800,by decide,by decide⟩ : ℚ) (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2501_valid endpointValue2502_valid endpointPass2501_10
theorem atomReplay2501 : Numerics.SpanFeatureBounds (atomOwner ⟨2501,by decide⟩) (atomSpan ⟨2501,by decide⟩) (atomLeft ⟨2501,by decide⟩) (atomRight ⟨2501,by decide⟩) := by
  have hs : atomSpan ⟨2501,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2501,by decide⟩ = (⟨439489171,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2501,by decide⟩ = (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2501_0_0j0
  · exact n2501_0_0j1
  · exact n2501_0_0j2
  · exact n2501_0_0j3
  · exact n2501_0_0j4
  · exact n2501_0_0j5
  · exact n2501_0_0j6
  · exact n2501_0_0j7
  · exact n2501_0_0j8
  · exact n2501_0_0j9
  · exact n2501_0_0j10
private theorem n2502_0_0j0 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t0
private theorem n2502_0_0j1 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t1
private theorem n2502_0_0j2 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t2
private theorem n2502_0_0j3 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t3
private theorem n2502_0_0j5 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t5
private theorem n2502_0_0j6 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2502_0_0v (fun _ => activeSpan124) n2502_0_0t6
private theorem n2502_0_0j7 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t7
private theorem n2502_0_0j8 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t8
private theorem n2502_0_0j9 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2502_0_0v (by simp) n2502_0_0t9
private theorem n2502_0_0j4 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2502_valid endpointValue2503_valid endpointPass2502_4
private theorem n2502_0_0j10 : SpanFeatureComponent (atomOwner ⟨2502,by decide⟩) 124 (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) (⟨81391,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2502_valid endpointValue2503_valid endpointPass2502_10
theorem atomReplay2502 : Numerics.SpanFeatureBounds (atomOwner ⟨2502,by decide⟩) (atomSpan ⟨2502,by decide⟩) (atomLeft ⟨2502,by decide⟩) (atomRight ⟨2502,by decide⟩) := by
  have hs : atomSpan ⟨2502,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2502,by decide⟩ = (⟨3516002029,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2502,by decide⟩ = (⟨81391,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2502_0_0j0
  · exact n2502_0_0j1
  · exact n2502_0_0j2
  · exact n2502_0_0j3
  · exact n2502_0_0j4
  · exact n2502_0_0j5
  · exact n2502_0_0j6
  · exact n2502_0_0j7
  · exact n2502_0_0j8
  · exact n2502_0_0j9
  · exact n2502_0_0j10
private theorem n2503_0_0j0 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t0
private theorem n2503_0_0j1 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t1
private theorem n2503_0_0j2 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t2
private theorem n2503_0_0j3 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t3
private theorem n2503_0_0j5 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t5
private theorem n2503_0_0j6 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2503_0_0v (fun _ => activeSpan124) n2503_0_0t6
private theorem n2503_0_0j7 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t7
private theorem n2503_0_0j8 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t8
private theorem n2503_0_0j9 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2503_0_0v (by simp) n2503_0_0t9
private theorem n2503_0_0j4 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2503_valid endpointValue2504_valid endpointPass2503_4
private theorem n2503_0_0j10 : SpanFeatureComponent (atomOwner ⟨2503,by decide⟩) 124 (⟨81391,131072,by decide,by decide⟩ : ℚ) (⟨140647235,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2503_valid endpointValue2504_valid endpointPass2503_10
theorem atomReplay2503 : Numerics.SpanFeatureBounds (atomOwner ⟨2503,by decide⟩) (atomSpan ⟨2503,by decide⟩) (atomLeft ⟨2503,by decide⟩) (atomRight ⟨2503,by decide⟩) := by
  have hs : atomSpan ⟨2503,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2503,by decide⟩ = (⟨81391,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2503,by decide⟩ = (⟨140647235,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2503_0_0j0
  · exact n2503_0_0j1
  · exact n2503_0_0j2
  · exact n2503_0_0j3
  · exact n2503_0_0j4
  · exact n2503_0_0j5
  · exact n2503_0_0j6
  · exact n2503_0_0j7
  · exact n2503_0_0j8
  · exact n2503_0_0j9
  · exact n2503_0_0j10
private theorem n2504_0_0j0 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t0
private theorem n2504_0_0j1 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t1
private theorem n2504_0_0j2 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t2
private theorem n2504_0_0j3 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t3
private theorem n2504_0_0j5 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t5
private theorem n2504_0_0j6 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2504_0_0v (fun _ => activeSpan124) n2504_0_0t6
private theorem n2504_0_0j7 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t7
private theorem n2504_0_0j8 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t8
private theorem n2504_0_0j9 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2504_0_0v (by simp) n2504_0_0t9
private theorem n2504_0_0j4 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2504_valid endpointValue2505_valid endpointPass2504_4
private theorem n2504_0_0j10 : SpanFeatureComponent (atomOwner ⟨2504,by decide⟩) 124 (⟨140647235,226492416,by decide,by decide⟩ : ℚ) (⟨439533881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2504_valid endpointValue2505_valid endpointPass2504_10
theorem atomReplay2504 : Numerics.SpanFeatureBounds (atomOwner ⟨2504,by decide⟩) (atomSpan ⟨2504,by decide⟩) (atomLeft ⟨2504,by decide⟩) (atomRight ⟨2504,by decide⟩) := by
  have hs : atomSpan ⟨2504,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2504,by decide⟩ = (⟨140647235,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2504,by decide⟩ = (⟨439533881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2504_0_0j0
  · exact n2504_0_0j1
  · exact n2504_0_0j2
  · exact n2504_0_0j3
  · exact n2504_0_0j4
  · exact n2504_0_0j5
  · exact n2504_0_0j6
  · exact n2504_0_0j7
  · exact n2504_0_0j8
  · exact n2504_0_0j9
  · exact n2504_0_0j10
private theorem n2505_0_0j0 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t0
private theorem n2505_0_0j1 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t1
private theorem n2505_0_0j2 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t2
private theorem n2505_0_0j3 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t3
private theorem n2505_0_0j5 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t5
private theorem n2505_0_0j6 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2505_0_0v (fun _ => activeSpan124) n2505_0_0t6
private theorem n2505_0_0j7 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t7
private theorem n2505_0_0j8 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t8
private theorem n2505_0_0j9 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2505_0_0v (by simp) n2505_0_0t9
private theorem n2505_0_0j4 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2505_valid endpointValue2506_valid endpointPass2505_4
private theorem n2505_0_0j10 : SpanFeatureComponent (atomOwner ⟨2505,by decide⟩) 124 (⟨439533881,707788800,by decide,by decide⟩ : ℚ) (⟨130235619,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2505_valid endpointValue2506_valid endpointPass2505_10
theorem atomReplay2505 : Numerics.SpanFeatureBounds (atomOwner ⟨2505,by decide⟩) (atomSpan ⟨2505,by decide⟩) (atomLeft ⟨2505,by decide⟩) (atomRight ⟨2505,by decide⟩) := by
  have hs : atomSpan ⟨2505,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2505,by decide⟩ = (⟨439533881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2505,by decide⟩ = (⟨130235619,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2505_0_0j0
  · exact n2505_0_0j1
  · exact n2505_0_0j2
  · exact n2505_0_0j3
  · exact n2505_0_0j4
  · exact n2505_0_0j5
  · exact n2505_0_0j6
  · exact n2505_0_0j7
  · exact n2505_0_0j8
  · exact n2505_0_0j9
  · exact n2505_0_0j10
private theorem n2506_0_0j0 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t0
private theorem n2506_0_0j1 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t1
private theorem n2506_0_0j2 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t2
private theorem n2506_0_0j3 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t3
private theorem n2506_0_0j5 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t5
private theorem n2506_0_0j6 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2506_0_0v (fun _ => activeSpan124) n2506_0_0t6
private theorem n2506_0_0j7 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t7
private theorem n2506_0_0j8 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t8
private theorem n2506_0_0j9 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2506_0_0v (by simp) n2506_0_0t9
private theorem n2506_0_0j4 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2506_valid endpointValue2507_valid endpointPass2506_4
private theorem n2506_0_0j10 : SpanFeatureComponent (atomOwner ⟨2506,by decide⟩) 124 (⟨130235619,209715200,by decide,by decide⟩ : ℚ) (⟨858509,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2506_valid endpointValue2507_valid endpointPass2506_10
theorem atomReplay2506 : Numerics.SpanFeatureBounds (atomOwner ⟨2506,by decide⟩) (atomSpan ⟨2506,by decide⟩) (atomLeft ⟨2506,by decide⟩) (atomRight ⟨2506,by decide⟩) := by
  have hs : atomSpan ⟨2506,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2506,by decide⟩ = (⟨130235619,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2506,by decide⟩ = (⟨858509,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2506_0_0j0
  · exact n2506_0_0j1
  · exact n2506_0_0j2
  · exact n2506_0_0j3
  · exact n2506_0_0j4
  · exact n2506_0_0j5
  · exact n2506_0_0j6
  · exact n2506_0_0j7
  · exact n2506_0_0j8
  · exact n2506_0_0j9
  · exact n2506_0_0j10
private theorem n2507_0_0j0 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t0
private theorem n2507_0_0j1 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t1
private theorem n2507_0_0j2 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t2
private theorem n2507_0_0j3 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t3
private theorem n2507_0_0j5 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t5
private theorem n2507_0_0j6 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2507_0_0v (fun _ => activeSpan124) n2507_0_0t6
private theorem n2507_0_0j7 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t7
private theorem n2507_0_0j8 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t8
private theorem n2507_0_0j9 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2507_0_0v (by simp) n2507_0_0t9
private theorem n2507_0_0j4 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2507_valid endpointValue2508_valid endpointPass2507_4
private theorem n2507_0_0j10 : SpanFeatureComponent (atomOwner ⟨2507,by decide⟩) 124 (⟨858509,1382400,by decide,by decide⟩ : ℚ) (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2507_valid endpointValue2508_valid endpointPass2507_10
theorem atomReplay2507 : Numerics.SpanFeatureBounds (atomOwner ⟨2507,by decide⟩) (atomSpan ⟨2507,by decide⟩) (atomLeft ⟨2507,by decide⟩) (atomRight ⟨2507,by decide⟩) := by
  have hs : atomSpan ⟨2507,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2507,by decide⟩ = (⟨858509,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2507,by decide⟩ = (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2507_0_0j0
  · exact n2507_0_0j1
  · exact n2507_0_0j2
  · exact n2507_0_0j3
  · exact n2507_0_0j4
  · exact n2507_0_0j5
  · exact n2507_0_0j6
  · exact n2507_0_0j7
  · exact n2507_0_0j8
  · exact n2507_0_0j9
  · exact n2507_0_0j10
private theorem n2508_0_0j0 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t0
private theorem n2508_0_0j1 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t1
private theorem n2508_0_0j2 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t2
private theorem n2508_0_0j3 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t3
private theorem n2508_0_0j5 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t5
private theorem n2508_0_0j6 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2508_0_0v (fun _ => activeSpan124) n2508_0_0t6
private theorem n2508_0_0j7 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t7
private theorem n2508_0_0j8 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t8
private theorem n2508_0_0j9 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2508_0_0v (by simp) n2508_0_0t9
private theorem n2508_0_0j4 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2508_valid endpointValue2509_valid endpointPass2508_4
private theorem n2508_0_0j10 : SpanFeatureComponent (atomOwner ⟨2508,by decide⟩) 124 (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2508_valid endpointValue2509_valid endpointPass2508_10
theorem atomReplay2508 : Numerics.SpanFeatureBounds (atomOwner ⟨2508,by decide⟩) (atomSpan ⟨2508,by decide⟩) (atomLeft ⟨2508,by decide⟩) (atomRight ⟨2508,by decide⟩) := by
  have hs : atomSpan ⟨2508,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2508,by decide⟩ = (⟨703308899,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2508,by decide⟩ = (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2508_0_0j0
  · exact n2508_0_0j1
  · exact n2508_0_0j2
  · exact n2508_0_0j3
  · exact n2508_0_0j4
  · exact n2508_0_0j5
  · exact n2508_0_0j6
  · exact n2508_0_0j7
  · exact n2508_0_0j8
  · exact n2508_0_0j9
  · exact n2508_0_0j10
private theorem n2509_0_0j0 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t0
private theorem n2509_0_0j1 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t1
private theorem n2509_0_0j2 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t2
private theorem n2509_0_0j3 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t3
private theorem n2509_0_0j5 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t5
private theorem n2509_0_0j6 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2509_0_0v (fun _ => activeSpan124) n2509_0_0t6
private theorem n2509_0_0j7 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t7
private theorem n2509_0_0j8 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t8
private theorem n2509_0_0j9 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2509_0_0v (by simp) n2509_0_0t9
private theorem n2509_0_0j4 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2509_valid endpointValue2510_valid endpointPass2509_4
private theorem n2509_0_0j10 : SpanFeatureComponent (atomOwner ⟨2509,by decide⟩) 124 (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) (⟨651229,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2509_valid endpointValue2510_valid endpointPass2509_10
theorem atomReplay2509 : Numerics.SpanFeatureBounds (atomOwner ⟨2509,by decide⟩) (atomSpan ⟨2509,by decide⟩) (atomLeft ⟨2509,by decide⟩) (atomRight ⟨2509,by decide⟩) := by
  have hs : atomSpan ⟨2509,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2509,by decide⟩ = (⟨28132723909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2509,by decide⟩ = (⟨651229,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2509_0_0j0
  · exact n2509_0_0j1
  · exact n2509_0_0j2
  · exact n2509_0_0j3
  · exact n2509_0_0j4
  · exact n2509_0_0j5
  · exact n2509_0_0j6
  · exact n2509_0_0j7
  · exact n2509_0_0j8
  · exact n2509_0_0j9
  · exact n2509_0_0j10
private theorem n2510_0_0j0 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t0
private theorem n2510_0_0j1 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t1
private theorem n2510_0_0j2 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t2
private theorem n2510_0_0j3 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t3
private theorem n2510_0_0j5 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t5
private theorem n2510_0_0j6 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2510_0_0v (fun _ => activeSpan124) n2510_0_0t6
private theorem n2510_0_0j7 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t7
private theorem n2510_0_0j8 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t8
private theorem n2510_0_0j9 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2510_0_0v (by simp) n2510_0_0t9
private theorem n2510_0_0j4 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2510_valid endpointValue2511_valid endpointPass2510_4
private theorem n2510_0_0j10 : SpanFeatureComponent (atomOwner ⟨2510,by decide⟩) 124 (⟨651229,1048576,by decide,by decide⟩ : ℚ) (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2510_valid endpointValue2511_valid endpointPass2510_10
theorem atomReplay2510 : Numerics.SpanFeatureBounds (atomOwner ⟨2510,by decide⟩) (atomSpan ⟨2510,by decide⟩) (atomLeft ⟨2510,by decide⟩) (atomRight ⟨2510,by decide⟩) := by
  have hs : atomSpan ⟨2510,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2510,by decide⟩ = (⟨651229,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2510,by decide⟩ = (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2510_0_0j0
  · exact n2510_0_0j1
  · exact n2510_0_0j2
  · exact n2510_0_0j3
  · exact n2510_0_0j4
  · exact n2510_0_0j5
  · exact n2510_0_0j6
  · exact n2510_0_0j7
  · exact n2510_0_0j8
  · exact n2510_0_0j9
  · exact n2510_0_0j10
private theorem n2511_0_0j0 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t0
private theorem n2511_0_0j1 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t1
private theorem n2511_0_0j2 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t2
private theorem n2511_0_0j3 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t3
private theorem n2511_0_0j5 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t5
private theorem n2511_0_0j6 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2511_0_0v (fun _ => activeSpan124) n2511_0_0t6
private theorem n2511_0_0j7 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t7
private theorem n2511_0_0j8 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t8
private theorem n2511_0_0j9 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2511_0_0v (by simp) n2511_0_0t9
private theorem n2511_0_0j4 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2511_valid endpointValue2512_valid endpointPass2511_4
private theorem n2511_0_0j10 : SpanFeatureComponent (atomOwner ⟨2511,by decide⟩) 124 (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2511_valid endpointValue2512_valid endpointPass2511_10
theorem atomReplay2511 : Numerics.SpanFeatureBounds (atomOwner ⟨2511,by decide⟩) (atomSpan ⟨2511,by decide⟩) (atomLeft ⟨2511,by decide⟩) (atomRight ⟨2511,by decide⟩) := by
  have hs : atomSpan ⟨2511,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2511,by decide⟩ = (⟨28133462627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2511,by decide⟩ = (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2511_0_0j0
  · exact n2511_0_0j1
  · exact n2511_0_0j2
  · exact n2511_0_0j3
  · exact n2511_0_0j4
  · exact n2511_0_0j5
  · exact n2511_0_0j6
  · exact n2511_0_0j7
  · exact n2511_0_0j8
  · exact n2511_0_0j9
  · exact n2511_0_0j10
private theorem n2512_0_0j0 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t0
private theorem n2512_0_0j1 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t1
private theorem n2512_0_0j2 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t2
private theorem n2512_0_0j3 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t3
private theorem n2512_0_0j5 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t5
private theorem n2512_0_0j6 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2512_0_0v (fun _ => activeSpan124) n2512_0_0t6
private theorem n2512_0_0j7 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t7
private theorem n2512_0_0j8 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t8
private theorem n2512_0_0j9 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2512_0_0v (by simp) n2512_0_0t9
private theorem n2512_0_0j4 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2512_valid endpointValue2513_valid endpointPass2512_4
private theorem n2512_0_0j10 : SpanFeatureComponent (atomOwner ⟨2512,by decide⟩) 124 (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) (⟨208401519,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2512_valid endpointValue2513_valid endpointPass2512_10
theorem atomReplay2512 : Numerics.SpanFeatureBounds (atomOwner ⟨2512,by decide⟩) (atomSpan ⟨2512,by decide⟩) (atomLeft ⟨2512,by decide⟩) (atomRight ⟨2512,by decide⟩) := by
  have hs : atomSpan ⟨2512,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2512,by decide⟩ = (⟨3516729173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2512,by decide⟩ = (⟨208401519,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2512_0_0j0
  · exact n2512_0_0j1
  · exact n2512_0_0j2
  · exact n2512_0_0j3
  · exact n2512_0_0j4
  · exact n2512_0_0j5
  · exact n2512_0_0j6
  · exact n2512_0_0j7
  · exact n2512_0_0j8
  · exact n2512_0_0j9
  · exact n2512_0_0j10
private theorem n2513_0_0j0 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t0
private theorem n2513_0_0j1 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t1
private theorem n2513_0_0j2 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t2
private theorem n2513_0_0j3 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t3
private theorem n2513_0_0j5 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t5
private theorem n2513_0_0j6 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2513_0_0v (fun _ => activeSpan124) n2513_0_0t6
private theorem n2513_0_0j7 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t7
private theorem n2513_0_0j8 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t8
private theorem n2513_0_0j9 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2513_0_0v (by simp) n2513_0_0t9
private theorem n2513_0_0j4 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2513_valid endpointValue2514_valid endpointPass2513_4
private theorem n2513_0_0j10 : SpanFeatureComponent (atomOwner ⟨2513,by decide⟩) 124 (⟨208401519,335544320,by decide,by decide⟩ : ℚ) (⟨54950347,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2513_valid endpointValue2514_valid endpointPass2513_10
theorem atomReplay2513 : Numerics.SpanFeatureBounds (atomOwner ⟨2513,by decide⟩) (atomSpan ⟨2513,by decide⟩) (atomLeft ⟨2513,by decide⟩) (atomRight ⟨2513,by decide⟩) := by
  have hs : atomSpan ⟨2513,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2513,by decide⟩ = (⟨208401519,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2513,by decide⟩ = (⟨54950347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2513_0_0j0
  · exact n2513_0_0j1
  · exact n2513_0_0j2
  · exact n2513_0_0j3
  · exact n2513_0_0j4
  · exact n2513_0_0j5
  · exact n2513_0_0j6
  · exact n2513_0_0j7
  · exact n2513_0_0j8
  · exact n2513_0_0j9
  · exact n2513_0_0j10
private theorem n2514_0_0j0 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t0
private theorem n2514_0_0j1 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t1
private theorem n2514_0_0j2 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t2
private theorem n2514_0_0j3 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t3
private theorem n2514_0_0j5 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t5
private theorem n2514_0_0j6 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2514_0_0v (fun _ => activeSpan124) n2514_0_0t6
private theorem n2514_0_0j7 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t7
private theorem n2514_0_0j8 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t8
private theorem n2514_0_0j9 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2514_0_0v (by simp) n2514_0_0t9
private theorem n2514_0_0j4 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2514_valid endpointValue2515_valid endpointPass2514_4
private theorem n2514_0_0j10 : SpanFeatureComponent (atomOwner ⟨2514,by decide⟩) 124 (⟨54950347,88473600,by decide,by decide⟩ : ℚ) (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2514_valid endpointValue2515_valid endpointPass2514_10
theorem atomReplay2514 : Numerics.SpanFeatureBounds (atomOwner ⟨2514,by decide⟩) (atomSpan ⟨2514,by decide⟩) (atomLeft ⟨2514,by decide⟩) (atomRight ⟨2514,by decide⟩) := by
  have hs : atomSpan ⟨2514,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2514,by decide⟩ = (⟨54950347,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2514,by decide⟩ = (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2514_0_0j0
  · exact n2514_0_0j1
  · exact n2514_0_0j2
  · exact n2514_0_0j3
  · exact n2514_0_0j4
  · exact n2514_0_0j5
  · exact n2514_0_0j6
  · exact n2514_0_0j7
  · exact n2514_0_0j8
  · exact n2514_0_0j9
  · exact n2514_0_0j10
private theorem n2515_0_0j0 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t0
private theorem n2515_0_0j1 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t1
private theorem n2515_0_0j2 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t2
private theorem n2515_0_0j3 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t3
private theorem n2515_0_0j5 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t5
private theorem n2515_0_0j6 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2515_0_0v (fun _ => activeSpan124) n2515_0_0t6
private theorem n2515_0_0j7 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t7
private theorem n2515_0_0j8 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t8
private theorem n2515_0_0j9 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2515_0_0v (by simp) n2515_0_0t9
private theorem n2515_0_0j4 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2515_valid endpointValue2516_valid endpointPass2515_4
private theorem n2515_0_0j10 : SpanFeatureComponent (atomOwner ⟨2515,by decide⟩) 124 (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) (⟨130256137,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2515_valid endpointValue2516_valid endpointPass2515_10
theorem atomReplay2515 : Numerics.SpanFeatureBounds (atomOwner ⟨2515,by decide⟩) (atomSpan ⟨2515,by decide⟩) (atomLeft ⟨2515,by decide⟩) (atomRight ⟨2515,by decide⟩) := by
  have hs : atomSpan ⟨2515,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2515,by decide⟩ = (⟨1125398047,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2515,by decide⟩ = (⟨130256137,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2515_0_0j0
  · exact n2515_0_0j1
  · exact n2515_0_0j2
  · exact n2515_0_0j3
  · exact n2515_0_0j4
  · exact n2515_0_0j5
  · exact n2515_0_0j6
  · exact n2515_0_0j7
  · exact n2515_0_0j8
  · exact n2515_0_0j9
  · exact n2515_0_0j10
private theorem n2516_0_0j0 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t0
private theorem n2516_0_0j1 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t1
private theorem n2516_0_0j2 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t2
private theorem n2516_0_0j3 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t3
private theorem n2516_0_0j5 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t5
private theorem n2516_0_0j6 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2516_0_0v (fun _ => activeSpan124) n2516_0_0t6
private theorem n2516_0_0j7 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t7
private theorem n2516_0_0j8 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t8
private theorem n2516_0_0j9 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2516_0_0v (by simp) n2516_0_0t9
private theorem n2516_0_0j4 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2516_valid endpointValue2517_valid endpointPass2516_4
private theorem n2516_0_0j10 : SpanFeatureComponent (atomOwner ⟨2516,by decide⟩) 124 (⟨130256137,209715200,by decide,by decide⟩ : ℚ) (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2516_valid endpointValue2517_valid endpointPass2516_10
theorem atomReplay2516 : Numerics.SpanFeatureBounds (atomOwner ⟨2516,by decide⟩) (atomSpan ⟨2516,by decide⟩) (atomLeft ⟨2516,by decide⟩) (atomRight ⟨2516,by decide⟩) := by
  have hs : atomSpan ⟨2516,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2516,by decide⟩ = (⟨130256137,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2516,by decide⟩ = (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2516_0_0j0
  · exact n2516_0_0j1
  · exact n2516_0_0j2
  · exact n2516_0_0j3
  · exact n2516_0_0j4
  · exact n2516_0_0j5
  · exact n2516_0_0j6
  · exact n2516_0_0j7
  · exact n2516_0_0j8
  · exact n2516_0_0j9
  · exact n2516_0_0j10
private theorem n2517_0_0j0 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t0
private theorem n2517_0_0j1 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t1
private theorem n2517_0_0j2 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t2
private theorem n2517_0_0j3 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t3
private theorem n2517_0_0j5 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t5
private theorem n2517_0_0j6 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2517_0_0v (fun _ => activeSpan124) n2517_0_0t6
private theorem n2517_0_0j7 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t7
private theorem n2517_0_0j8 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t8
private theorem n2517_0_0j9 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2517_0_0v (by simp) n2517_0_0t9
private theorem n2517_0_0j4 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2517_valid endpointValue2518_valid endpointPass2517_4
private theorem n2517_0_0j10 : SpanFeatureComponent (atomOwner ⟨2517,by decide⟩) 124 (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) (⟨87925241,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2517_valid endpointValue2518_valid endpointPass2517_10
theorem atomReplay2517 : Numerics.SpanFeatureBounds (atomOwner ⟨2517,by decide⟩) (atomSpan ⟨2517,by decide⟩) (atomLeft ⟨2517,by decide⟩) (atomRight ⟨2517,by decide⟩) := by
  have hs : atomSpan ⟨2517,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2517,by decide⟩ = (⟨28135700909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2517,by decide⟩ = (⟨87925241,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2517_0_0j0
  · exact n2517_0_0j1
  · exact n2517_0_0j2
  · exact n2517_0_0j3
  · exact n2517_0_0j4
  · exact n2517_0_0j5
  · exact n2517_0_0j6
  · exact n2517_0_0j7
  · exact n2517_0_0j8
  · exact n2517_0_0j9
  · exact n2517_0_0j10
private theorem n2518_0_0j0 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t0
private theorem n2518_0_0j1 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t1
private theorem n2518_0_0j2 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t2
private theorem n2518_0_0j3 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t3
private theorem n2518_0_0j5 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t5
private theorem n2518_0_0j6 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2518_0_0v (fun _ => activeSpan124) n2518_0_0t6
private theorem n2518_0_0j7 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t7
private theorem n2518_0_0j8 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t8
private theorem n2518_0_0j9 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2518_0_0v (by simp) n2518_0_0t9
private theorem n2518_0_0j4 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2518_valid endpointValue2519_valid endpointPass2518_4
private theorem n2518_0_0j10 : SpanFeatureComponent (atomOwner ⟨2518,by decide⟩) 124 (⟨87925241,141557760,by decide,by decide⟩ : ℚ) (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2518_valid endpointValue2519_valid endpointPass2518_10
theorem atomReplay2518 : Numerics.SpanFeatureBounds (atomOwner ⟨2518,by decide⟩) (atomSpan ⟨2518,by decide⟩) (atomLeft ⟨2518,by decide⟩) (atomRight ⟨2518,by decide⟩) := by
  have hs : atomSpan ⟨2518,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2518,by decide⟩ = (⟨87925241,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2518,by decide⟩ = (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2518_0_0j0
  · exact n2518_0_0j1
  · exact n2518_0_0j2
  · exact n2518_0_0j3
  · exact n2518_0_0j4
  · exact n2518_0_0j5
  · exact n2518_0_0j6
  · exact n2518_0_0j7
  · exact n2518_0_0j8
  · exact n2518_0_0j9
  · exact n2518_0_0j10
private theorem n2519_0_0j0 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t0
private theorem n2519_0_0j1 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t1
private theorem n2519_0_0j2 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t2
private theorem n2519_0_0j3 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t3
private theorem n2519_0_0j5 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t5
private theorem n2519_0_0j6 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2519_0_0v (fun _ => activeSpan124) n2519_0_0t6
private theorem n2519_0_0j7 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t7
private theorem n2519_0_0j8 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t8
private theorem n2519_0_0j9 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2519_0_0v (by simp) n2519_0_0t9
private theorem n2519_0_0j4 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2519_valid endpointValue2520_valid endpointPass2519_4
private theorem n2519_0_0j10 : SpanFeatureComponent (atomOwner ⟨2519,by decide⟩) 124 (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) (⟨140684161,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2519_valid endpointValue2520_valid endpointPass2519_10
theorem atomReplay2519 : Numerics.SpanFeatureBounds (atomOwner ⟨2519,by decide⟩) (atomSpan ⟨2519,by decide⟩) (atomLeft ⟨2519,by decide⟩) (atomRight ⟨2519,by decide⟩) := by
  have hs : atomSpan ⟨2519,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2519,by decide⟩ = (⟨1042090897,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2519,by decide⟩ = (⟨140684161,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2519_0_0j0
  · exact n2519_0_0j1
  · exact n2519_0_0j2
  · exact n2519_0_0j3
  · exact n2519_0_0j4
  · exact n2519_0_0j5
  · exact n2519_0_0j6
  · exact n2519_0_0j7
  · exact n2519_0_0j8
  · exact n2519_0_0j9
  · exact n2519_0_0j10
private theorem n2520_0_0j0 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t0
private theorem n2520_0_0j1 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t1
private theorem n2520_0_0j2 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t2
private theorem n2520_0_0j3 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t3
private theorem n2520_0_0j5 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t5
private theorem n2520_0_0j6 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2520_0_0v (fun _ => activeSpan124) n2520_0_0t6
private theorem n2520_0_0j7 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t7
private theorem n2520_0_0j8 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t8
private theorem n2520_0_0j9 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2520_0_0v (by simp) n2520_0_0t9
private theorem n2520_0_0j4 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2520_valid endpointValue2521_valid endpointPass2520_4
private theorem n2520_0_0j10 : SpanFeatureComponent (atomOwner ⟨2520,by decide⟩) 124 (⟨140684161,226492416,by decide,by decide⟩ : ℚ) (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2520_valid endpointValue2521_valid endpointPass2520_10
theorem atomReplay2520 : Numerics.SpanFeatureBounds (atomOwner ⟨2520,by decide⟩) (atomSpan ⟨2520,by decide⟩) (atomLeft ⟨2520,by decide⟩) (atomRight ⟨2520,by decide⟩) := by
  have hs : atomSpan ⟨2520,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2520,by decide⟩ = (⟨140684161,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2520,by decide⟩ = (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2520_0_0j0
  · exact n2520_0_0j1
  · exact n2520_0_0j2
  · exact n2520_0_0j3
  · exact n2520_0_0j4
  · exact n2520_0_0j5
  · exact n2520_0_0j6
  · exact n2520_0_0j7
  · exact n2520_0_0j8
  · exact n2520_0_0j9
  · exact n2520_0_0j10
private theorem n2521_0_0j0 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t0
private theorem n2521_0_0j1 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t1
private theorem n2521_0_0j2 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t2
private theorem n2521_0_0j3 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t3
private theorem n2521_0_0j5 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t5
private theorem n2521_0_0j6 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2521_0_0v (fun _ => activeSpan124) n2521_0_0t6
private theorem n2521_0_0j7 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t7
private theorem n2521_0_0j8 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t8
private theorem n2521_0_0j9 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2521_0_0v (by simp) n2521_0_0t9
private theorem n2521_0_0j4 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2521_valid endpointValue2522_valid endpointPass2521_4
private theorem n2521_0_0j10 : SpanFeatureComponent (atomOwner ⟨2521,by decide⟩) 124 (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) (⟨254427,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2521_valid endpointValue2522_valid endpointPass2521_10
theorem atomReplay2521 : Numerics.SpanFeatureBounds (atomOwner ⟨2521,by decide⟩) (atomSpan ⟨2521,by decide⟩) (atomLeft ⟨2521,by decide⟩) (atomRight ⟨2521,by decide⟩) := by
  have hs : atomSpan ⟨2521,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2521,by decide⟩ = (⟨28137211057,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2521,by decide⟩ = (⟨254427,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2521_0_0j0
  · exact n2521_0_0j1
  · exact n2521_0_0j2
  · exact n2521_0_0j3
  · exact n2521_0_0j4
  · exact n2521_0_0j5
  · exact n2521_0_0j6
  · exact n2521_0_0j7
  · exact n2521_0_0j8
  · exact n2521_0_0j9
  · exact n2521_0_0j10
private theorem n2522_0_0j0 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t0
private theorem n2522_0_0j1 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t1
private theorem n2522_0_0j2 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t2
private theorem n2522_0_0j3 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t3
private theorem n2522_0_0j5 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t5
private theorem n2522_0_0j6 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2522_0_0v (fun _ => activeSpan124) n2522_0_0t6
private theorem n2522_0_0j7 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t7
private theorem n2522_0_0j8 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t8
private theorem n2522_0_0j9 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2522_0_0v (by simp) n2522_0_0t9
private theorem n2522_0_0j4 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2522_valid endpointValue2523_valid endpointPass2522_4
private theorem n2522_0_0j10 : SpanFeatureComponent (atomOwner ⟨2522,by decide⟩) 124 (⟨254427,409600,by decide,by decide⟩ : ℚ) (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2522_valid endpointValue2523_valid endpointPass2522_10
theorem atomReplay2522 : Numerics.SpanFeatureBounds (atomOwner ⟨2522,by decide⟩) (atomSpan ⟨2522,by decide⟩) (atomLeft ⟨2522,by decide⟩) (atomRight ⟨2522,by decide⟩) := by
  have hs : atomSpan ⟨2522,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2522,by decide⟩ = (⟨254427,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2522,by decide⟩ = (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2522_0_0j0
  · exact n2522_0_0j1
  · exact n2522_0_0j2
  · exact n2522_0_0j3
  · exact n2522_0_0j4
  · exact n2522_0_0j5
  · exact n2522_0_0j6
  · exact n2522_0_0j7
  · exact n2522_0_0j8
  · exact n2522_0_0j9
  · exact n2522_0_0j10
private theorem n2523_0_0j0 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t0
private theorem n2523_0_0j1 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t1
private theorem n2523_0_0j2 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t2
private theorem n2523_0_0j3 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t3
private theorem n2523_0_0j5 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t5
private theorem n2523_0_0j6 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2523_0_0v (fun _ => activeSpan124) n2523_0_0t6
private theorem n2523_0_0j7 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t7
private theorem n2523_0_0j8 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t8
private theorem n2523_0_0j9 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2523_0_0v (by simp) n2523_0_0t9
private theorem n2523_0_0j4 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2523_valid endpointValue2524_valid endpointPass2523_4
private theorem n2523_0_0j10 : SpanFeatureComponent (atomOwner ⟨2523,by decide⟩) 124 (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2523_valid endpointValue2524_valid endpointPass2523_10
theorem atomReplay2523 : Numerics.SpanFeatureBounds (atomOwner ⟨2523,by decide⟩) (atomSpan ⟨2523,by decide⟩) (atomLeft ⟨2523,by decide⟩) (atomRight ⟨2523,by decide⟩) := by
  have hs : atomSpan ⟨2523,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2523,by decide⟩ = (⟨1125518855,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2523,by decide⟩ = (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2523_0_0j0
  · exact n2523_0_0j1
  · exact n2523_0_0j2
  · exact n2523_0_0j3
  · exact n2523_0_0j4
  · exact n2523_0_0j5
  · exact n2523_0_0j6
  · exact n2523_0_0j7
  · exact n2523_0_0j8
  · exact n2523_0_0j9
  · exact n2523_0_0j10
private theorem n2524_0_0j0 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t0
private theorem n2524_0_0j1 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t1
private theorem n2524_0_0j2 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t2
private theorem n2524_0_0j3 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t3
private theorem n2524_0_0j5 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t5
private theorem n2524_0_0j6 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2524_0_0v (fun _ => activeSpan124) n2524_0_0t6
private theorem n2524_0_0j7 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t7
private theorem n2524_0_0j8 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t8
private theorem n2524_0_0j9 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2524_0_0v (by simp) n2524_0_0t9
private theorem n2524_0_0j4 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2524_valid endpointValue2525_valid endpointPass2524_4
private theorem n2524_0_0j10 : SpanFeatureComponent (atomOwner ⟨2524,by decide⟩) 124 (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) (⟨41687015,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2524_valid endpointValue2525_valid endpointPass2524_10
theorem atomReplay2524 : Numerics.SpanFeatureBounds (atomOwner ⟨2524,by decide⟩) (atomSpan ⟨2524,by decide⟩) (atomLeft ⟨2524,by decide⟩) (atomRight ⟨2524,by decide⟩) := by
  have hs : atomSpan ⟨2524,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2524,by decide⟩ = (⟨3517294103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2524,by decide⟩ = (⟨41687015,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2524_0_0j0
  · exact n2524_0_0j1
  · exact n2524_0_0j2
  · exact n2524_0_0j3
  · exact n2524_0_0j4
  · exact n2524_0_0j5
  · exact n2524_0_0j6
  · exact n2524_0_0j7
  · exact n2524_0_0j8
  · exact n2524_0_0j9
  · exact n2524_0_0j10
private theorem n2525_0_0j0 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t0
private theorem n2525_0_0j1 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t1
private theorem n2525_0_0j2 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t2
private theorem n2525_0_0j3 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t3
private theorem n2525_0_0j5 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t5
private theorem n2525_0_0j6 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2525_0_0v (fun _ => activeSpan124) n2525_0_0t6
private theorem n2525_0_0j7 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t7
private theorem n2525_0_0j8 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t8
private theorem n2525_0_0j9 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2525_0_0v (by simp) n2525_0_0t9
private theorem n2525_0_0j4 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2525_valid endpointValue2526_valid endpointPass2525_4
private theorem n2525_0_0j10 : SpanFeatureComponent (atomOwner ⟨2525,by decide⟩) 124 (⟨41687015,67108864,by decide,by decide⟩ : ℚ) (⟨439673723,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2525_valid endpointValue2526_valid endpointPass2525_10
theorem atomReplay2525 : Numerics.SpanFeatureBounds (atomOwner ⟨2525,by decide⟩) (atomSpan ⟨2525,by decide⟩) (atomLeft ⟨2525,by decide⟩) (atomRight ⟨2525,by decide⟩) := by
  have hs : atomSpan ⟨2525,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2525,by decide⟩ = (⟨41687015,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2525,by decide⟩ = (⟨439673723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2525_0_0j0
  · exact n2525_0_0j1
  · exact n2525_0_0j2
  · exact n2525_0_0j3
  · exact n2525_0_0j4
  · exact n2525_0_0j5
  · exact n2525_0_0j6
  · exact n2525_0_0j7
  · exact n2525_0_0j8
  · exact n2525_0_0j9
  · exact n2525_0_0j10
private theorem n2526_0_0j0 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t0
private theorem n2526_0_0j1 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t1
private theorem n2526_0_0j2 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t2
private theorem n2526_0_0j3 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t3
private theorem n2526_0_0j5 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t5
private theorem n2526_0_0j6 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2526_0_0v (fun _ => activeSpan124) n2526_0_0t6
private theorem n2526_0_0j7 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t7
private theorem n2526_0_0j8 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t8
private theorem n2526_0_0j9 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2526_0_0v (by simp) n2526_0_0t9
private theorem n2526_0_0j4 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2526_valid endpointValue2527_valid endpointPass2526_4
private theorem n2526_0_0j10 : SpanFeatureComponent (atomOwner ⟨2526,by decide⟩) 124 (⟨439673723,707788800,by decide,by decide⟩ : ℚ) (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2526_valid endpointValue2527_valid endpointPass2526_10
theorem atomReplay2526 : Numerics.SpanFeatureBounds (atomOwner ⟨2526,by decide⟩) (atomSpan ⟨2526,by decide⟩) (atomLeft ⟨2526,by decide⟩) (atomRight ⟨2526,by decide⟩) := by
  have hs : atomSpan ⟨2526,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2526,by decide⟩ = (⟨439673723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2526,by decide⟩ = (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2526_0_0j0
  · exact n2526_0_0j1
  · exact n2526_0_0j2
  · exact n2526_0_0j3
  · exact n2526_0_0j4
  · exact n2526_0_0j5
  · exact n2526_0_0j6
  · exact n2526_0_0j7
  · exact n2526_0_0j8
  · exact n2526_0_0j9
  · exact n2526_0_0j10
private theorem n2527_0_0j0 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t0
private theorem n2527_0_0j1 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t1
private theorem n2527_0_0j2 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t2
private theorem n2527_0_0j3 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t3
private theorem n2527_0_0j5 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t5
private theorem n2527_0_0j6 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2527_0_0v (fun _ => activeSpan124) n2527_0_0t6
private theorem n2527_0_0j7 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t7
private theorem n2527_0_0j8 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t8
private theorem n2527_0_0j9 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2527_0_0v (by simp) n2527_0_0t9
private theorem n2527_0_0j4 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2527_valid endpointValue2528_valid endpointPass2527_4
private theorem n2527_0_0j10 : SpanFeatureComponent (atomOwner ⟨2527,by decide⟩) 124 (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) (⟨26055451,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2527_valid endpointValue2528_valid endpointPass2527_10
theorem atomReplay2527 : Numerics.SpanFeatureBounds (atomOwner ⟨2527,by decide⟩) (atomSpan ⟨2527,by decide⟩) (atomLeft ⟨2527,by decide⟩) (atomRight ⟨2527,by decide⟩) := by
  have hs : atomSpan ⟨2527,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2527,by decide⟩ = (⟨28139502259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2527,by decide⟩ = (⟨26055451,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2527_0_0j0
  · exact n2527_0_0j1
  · exact n2527_0_0j2
  · exact n2527_0_0j3
  · exact n2527_0_0j4
  · exact n2527_0_0j5
  · exact n2527_0_0j6
  · exact n2527_0_0j7
  · exact n2527_0_0j8
  · exact n2527_0_0j9
  · exact n2527_0_0j10

theorem replayPart78 : CoversIndices AtomReplayed 2496 2528 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2496 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2496
  · intro h
    exact atomReplay2497
  · intro h
    exact atomReplay2498
  · intro h
    exact atomReplay2499
  · intro h
    exact atomReplay2500
  · intro h
    exact atomReplay2501
  · intro h
    exact atomReplay2502
  · intro h
    exact atomReplay2503
  · intro h
    exact atomReplay2504
  · intro h
    exact atomReplay2505
  · intro h
    exact atomReplay2506
  · intro h
    exact atomReplay2507
  · intro h
    exact atomReplay2508
  · intro h
    exact atomReplay2509
  · intro h
    exact atomReplay2510
  · intro h
    exact atomReplay2511
  · intro h
    exact atomReplay2512
  · intro h
    exact atomReplay2513
  · intro h
    exact atomReplay2514
  · intro h
    exact atomReplay2515
  · intro h
    exact atomReplay2516
  · intro h
    exact atomReplay2517
  · intro h
    exact atomReplay2518
  · intro h
    exact atomReplay2519
  · intro h
    exact atomReplay2520
  · intro h
    exact atomReplay2521
  · intro h
    exact atomReplay2522
  · intro h
    exact atomReplay2523
  · intro h
    exact atomReplay2524
  · intro h
    exact atomReplay2525
  · intro h
    exact atomReplay2526
  · intro h
    exact atomReplay2527
end Frankl.CertificateFeature
