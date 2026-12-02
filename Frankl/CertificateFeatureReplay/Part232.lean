import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part232
import Frankl.CertificateFeatureReplay.Part230
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7424_0_0j0 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t0
private theorem n7424_0_0j1 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t1
private theorem n7424_0_0j2 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t2
private theorem n7424_0_0j3 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t3
private theorem n7424_0_0j5 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t5
private theorem n7424_0_0j6 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7424_0_0v (fun _ => activeSpan132) n7424_0_0t6
private theorem n7424_0_0j7 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t7
private theorem n7424_0_0j8 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t8
private theorem n7424_0_0j9 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7424_0_0v (by simp) n7424_0_0t9
private theorem n7424_0_0j4 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7424_valid endpointValue7425_valid endpointPass7424_4
private theorem n7424_0_0j10 : SpanFeatureComponent (atomOwner ⟨7424,by decide⟩) 132 (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) (⟨7302257,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7424_valid endpointValue7425_valid endpointPass7424_10
theorem atomReplay7424 : Numerics.SpanFeatureBounds (atomOwner ⟨7424,by decide⟩) (atomSpan ⟨7424,by decide⟩) (atomLeft ⟨7424,by decide⟩) (atomRight ⟨7424,by decide⟩) := by
  have hs : atomSpan ⟨7424,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7424,by decide⟩ = (⟨3738700889,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7424,by decide⟩ = (⟨7302257,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7424_0_0j0
  · exact n7424_0_0j1
  · exact n7424_0_0j2
  · exact n7424_0_0j3
  · exact n7424_0_0j4
  · exact n7424_0_0j5
  · exact n7424_0_0j6
  · exact n7424_0_0j7
  · exact n7424_0_0j8
  · exact n7424_0_0j9
  · exact n7424_0_0j10
private theorem n7425_0_0j0 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t0
private theorem n7425_0_0j1 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t1
private theorem n7425_0_0j2 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t2
private theorem n7425_0_0j3 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t3
private theorem n7425_0_0j5 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t5
private theorem n7425_0_0j6 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7425_0_0v (fun _ => activeSpan132) n7425_0_0t6
private theorem n7425_0_0j7 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t7
private theorem n7425_0_0j8 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t8
private theorem n7425_0_0j9 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7425_0_0v (by simp) n7425_0_0t9
private theorem n7425_0_0j4 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7425_valid endpointValue7426_valid endpointPass7425_4
private theorem n7425_0_0j10 : SpanFeatureComponent (atomOwner ⟨7425,by decide⟩) 132 (⟨7302257,11059200,by decide,by decide⟩ : ℚ) (⟨27694897,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7425_valid endpointValue7426_valid endpointPass7425_10
theorem atomReplay7425 : Numerics.SpanFeatureBounds (atomOwner ⟨7425,by decide⟩) (atomSpan ⟨7425,by decide⟩) (atomLeft ⟨7425,by decide⟩) (atomRight ⟨7425,by decide⟩) := by
  have hs : atomSpan ⟨7425,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7425,by decide⟩ = (⟨7302257,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7425,by decide⟩ = (⟨27694897,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7425_0_0j0
  · exact n7425_0_0j1
  · exact n7425_0_0j2
  · exact n7425_0_0j3
  · exact n7425_0_0j4
  · exact n7425_0_0j5
  · exact n7425_0_0j6
  · exact n7425_0_0j7
  · exact n7425_0_0j8
  · exact n7425_0_0j9
  · exact n7425_0_0j10
private theorem n7426_0_0j0 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t0
private theorem n7426_0_0j1 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t1
private theorem n7426_0_0j2 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t2
private theorem n7426_0_0j3 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t3
private theorem n7426_0_0j5 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t5
private theorem n7426_0_0j6 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7426_0_0v (fun _ => activeSpan132) n7426_0_0t6
private theorem n7426_0_0j7 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t7
private theorem n7426_0_0j8 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t8
private theorem n7426_0_0j9 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7426_0_0v (by simp) n7426_0_0t9
private theorem n7426_0_0j4 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7426_valid endpointValue7427_valid endpointPass7426_4
private theorem n7426_0_0j10 : SpanFeatureComponent (atomOwner ⟨7426,by decide⟩) 132 (⟨27694897,41943040,by decide,by decide⟩ : ℚ) (⟨467358427,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7426_valid endpointValue7427_valid endpointPass7426_10
theorem atomReplay7426 : Numerics.SpanFeatureBounds (atomOwner ⟨7426,by decide⟩) (atomSpan ⟨7426,by decide⟩) (atomLeft ⟨7426,by decide⟩) (atomRight ⟨7426,by decide⟩) := by
  have hs : atomSpan ⟨7426,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7426,by decide⟩ = (⟨27694897,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7426,by decide⟩ = (⟨467358427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7426_0_0j0
  · exact n7426_0_0j1
  · exact n7426_0_0j2
  · exact n7426_0_0j3
  · exact n7426_0_0j4
  · exact n7426_0_0j5
  · exact n7426_0_0j6
  · exact n7426_0_0j7
  · exact n7426_0_0j8
  · exact n7426_0_0j9
  · exact n7426_0_0j10
private theorem n7427_0_0j0 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t0
private theorem n7427_0_0j1 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t1
private theorem n7427_0_0j2 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t2
private theorem n7427_0_0j3 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t3
private theorem n7427_0_0j5 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t5
private theorem n7427_0_0j6 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7427_0_0v (fun _ => activeSpan132) n7427_0_0t6
private theorem n7427_0_0j7 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t7
private theorem n7427_0_0j8 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t8
private theorem n7427_0_0j9 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7427_0_0v (by simp) n7427_0_0t9
private theorem n7427_0_0j4 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7427_valid endpointValue7428_valid endpointPass7427_4
private theorem n7427_0_0j10 : SpanFeatureComponent (atomOwner ⟨7427,by decide⟩) 132 (⟨467358427,707788800,by decide,by decide⟩ : ℚ) (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7427_valid endpointValue7428_valid endpointPass7427_10
theorem atomReplay7427 : Numerics.SpanFeatureBounds (atomOwner ⟨7427,by decide⟩) (atomSpan ⟨7427,by decide⟩) (atomLeft ⟨7427,by decide⟩) (atomRight ⟨7427,by decide⟩) := by
  have hs : atomSpan ⟨7427,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7427,by decide⟩ = (⟨467358427,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7427,by decide⟩ = (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7427_0_0j0
  · exact n7427_0_0j1
  · exact n7427_0_0j2
  · exact n7427_0_0j3
  · exact n7427_0_0j4
  · exact n7427_0_0j5
  · exact n7427_0_0j6
  · exact n7427_0_0j7
  · exact n7427_0_0j8
  · exact n7427_0_0j9
  · exact n7427_0_0j10
private theorem n7428_0_0j0 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t0
private theorem n7428_0_0j1 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t1
private theorem n7428_0_0j2 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t2
private theorem n7428_0_0j3 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t3
private theorem n7428_0_0j5 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t5
private theorem n7428_0_0j6 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7428_0_0v (fun _ => activeSpan132) n7428_0_0t6
private theorem n7428_0_0j7 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t7
private theorem n7428_0_0j8 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t8
private theorem n7428_0_0j9 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7428_0_0v (by simp) n7428_0_0t9
private theorem n7428_0_0j4 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7428_valid endpointValue7429_valid endpointPass7428_4
private theorem n7428_0_0j10 : SpanFeatureComponent (atomOwner ⟨7428,by decide⟩) 132 (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7428_valid endpointValue7429_valid endpointPass7428_10
theorem atomReplay7428 : Numerics.SpanFeatureBounds (atomOwner ⟨7428,by decide⟩) (atomSpan ⟨7428,by decide⟩) (atomLeft ⟨7428,by decide⟩) (atomRight ⟨7428,by decide⟩) := by
  have hs : atomSpan ⟨7428,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7428,by decide⟩ = (⟨1107821001,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7428,by decide⟩ = (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7428_0_0j0
  · exact n7428_0_0j1
  · exact n7428_0_0j2
  · exact n7428_0_0j3
  · exact n7428_0_0j4
  · exact n7428_0_0j5
  · exact n7428_0_0j6
  · exact n7428_0_0j7
  · exact n7428_0_0j8
  · exact n7428_0_0j9
  · exact n7428_0_0j10
private theorem n7429_0_0j0 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t0
private theorem n7429_0_0j1 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t1
private theorem n7429_0_0j2 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t2
private theorem n7429_0_0j3 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t3
private theorem n7429_0_0j5 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t5
private theorem n7429_0_0j6 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7429_0_0v (fun _ => activeSpan132) n7429_0_0t6
private theorem n7429_0_0j7 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t7
private theorem n7429_0_0j8 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t8
private theorem n7429_0_0j9 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7429_0_0v (by simp) n7429_0_0t9
private theorem n7429_0_0j4 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7429_valid endpointValue7430_valid endpointPass7429_4
private theorem n7429_0_0j10 : SpanFeatureComponent (atomOwner ⟨7429,by decide⟩) 132 (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7429_valid endpointValue7430_valid endpointPass7429_10
theorem atomReplay7429 : Numerics.SpanFeatureBounds (atomOwner ⟨7429,by decide⟩) (atomSpan ⟨7429,by decide⟩) (atomLeft ⟨7429,by decide⟩) (atomRight ⟨7429,by decide⟩) := by
  have hs : atomSpan ⟨7429,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7429,by decide⟩ = (⟨3738924541,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7429,by decide⟩ = (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7429_0_0j0
  · exact n7429_0_0j1
  · exact n7429_0_0j2
  · exact n7429_0_0j3
  · exact n7429_0_0j4
  · exact n7429_0_0j5
  · exact n7429_0_0j6
  · exact n7429_0_0j7
  · exact n7429_0_0j8
  · exact n7429_0_0j9
  · exact n7429_0_0j10
private theorem n7430_0_0j0 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t0
private theorem n7430_0_0j1 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t1
private theorem n7430_0_0j2 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t2
private theorem n7430_0_0j3 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t3
private theorem n7430_0_0j5 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t5
private theorem n7430_0_0j6 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7430_0_0v (fun _ => activeSpan132) n7430_0_0t6
private theorem n7430_0_0j7 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t7
private theorem n7430_0_0j8 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t8
private theorem n7430_0_0j9 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7430_0_0v (by simp) n7430_0_0t9
private theorem n7430_0_0j4 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7430_valid endpointValue7431_valid endpointPass7430_4
private theorem n7430_0_0j10 : SpanFeatureComponent (atomOwner ⟨7430,by decide⟩) 132 (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) (⟨2163763,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7430_valid endpointValue7431_valid endpointPass7430_10
theorem atomReplay7430 : Numerics.SpanFeatureBounds (atomOwner ⟨7430,by decide⟩) (atomSpan ⟨7430,by decide⟩) (atomLeft ⟨7430,by decide⟩) (atomRight ⟨7430,by decide⟩) := by
  have hs : atomSpan ⟨7430,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7430,by decide⟩ = (⟨1196465089,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7430,by decide⟩ = (⟨2163763,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7430_0_0j0
  · exact n7430_0_0j1
  · exact n7430_0_0j2
  · exact n7430_0_0j3
  · exact n7430_0_0j4
  · exact n7430_0_0j5
  · exact n7430_0_0j6
  · exact n7430_0_0j7
  · exact n7430_0_0j8
  · exact n7430_0_0j9
  · exact n7430_0_0j10
private theorem n7431_0_0j0 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t0
private theorem n7431_0_0j1 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t1
private theorem n7431_0_0j2 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t2
private theorem n7431_0_0j3 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t3
private theorem n7431_0_0j5 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t5
private theorem n7431_0_0j6 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7431_0_0v (fun _ => activeSpan132) n7431_0_0t6
private theorem n7431_0_0j7 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t7
private theorem n7431_0_0j8 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t8
private theorem n7431_0_0j9 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7431_0_0v (by simp) n7431_0_0t9
private theorem n7431_0_0j4 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7431_valid endpointValue7432_valid endpointPass7431_4
private theorem n7431_0_0j10 : SpanFeatureComponent (atomOwner ⟨7431,by decide⟩) 132 (⟨2163763,3276800,by decide,by decide⟩ : ℚ) (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7431_valid endpointValue7432_valid endpointPass7431_10
theorem atomReplay7431 : Numerics.SpanFeatureBounds (atomOwner ⟨7431,by decide⟩) (atomSpan ⟨7431,by decide⟩) (atomLeft ⟨7431,by decide⟩) (atomRight ⟨7431,by decide⟩) := by
  have hs : atomSpan ⟨7431,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7431,by decide⟩ = (⟨2163763,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7431,by decide⟩ = (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7431_0_0j0
  · exact n7431_0_0j1
  · exact n7431_0_0j2
  · exact n7431_0_0j3
  · exact n7431_0_0j4
  · exact n7431_0_0j5
  · exact n7431_0_0j6
  · exact n7431_0_0j7
  · exact n7431_0_0j8
  · exact n7431_0_0j9
  · exact n7431_0_0j10
private theorem n7432_0_0j0 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t0
private theorem n7432_0_0j1 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t1
private theorem n7432_0_0j2 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t2
private theorem n7432_0_0j3 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t3
private theorem n7432_0_0j5 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t5
private theorem n7432_0_0j6 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7432_0_0v (fun _ => activeSpan132) n7432_0_0t6
private theorem n7432_0_0j7 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t7
private theorem n7432_0_0j8 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t8
private theorem n7432_0_0j9 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7432_0_0v (by simp) n7432_0_0t9
private theorem n7432_0_0j4 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7432_valid endpointValue7433_valid endpointPass7432_4
private theorem n7432_0_0j10 : SpanFeatureComponent (atomOwner ⟨7432,by decide⟩) 132 (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7432_valid endpointValue7433_valid endpointPass7432_10
theorem atomReplay7432 : Numerics.SpanFeatureBounds (atomOwner ⟨7432,by decide⟩) (atomSpan ⟨7432,by decide⟩) (atomLeft ⟨7432,by decide⟩) (atomRight ⟨7432,by decide⟩) := by
  have hs : atomSpan ⟨7432,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7432,by decide⟩ = (⟨29912093783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7432,by decide⟩ = (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7432_0_0j0
  · exact n7432_0_0j1
  · exact n7432_0_0j2
  · exact n7432_0_0j3
  · exact n7432_0_0j4
  · exact n7432_0_0j5
  · exact n7432_0_0j6
  · exact n7432_0_0j7
  · exact n7432_0_0j8
  · exact n7432_0_0j9
  · exact n7432_0_0j10
private theorem n7433_0_0j0 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t0
private theorem n7433_0_0j1 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t1
private theorem n7433_0_0j2 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t2
private theorem n7433_0_0j3 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t3
private theorem n7433_0_0j5 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t5
private theorem n7433_0_0j6 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7433_0_0v (fun _ => activeSpan132) n7433_0_0t6
private theorem n7433_0_0j7 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t7
private theorem n7433_0_0j8 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t8
private theorem n7433_0_0j9 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7433_0_0v (by simp) n7433_0_0t9
private theorem n7433_0_0j4 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7433_valid endpointValue7434_valid endpointPass7433_4
private theorem n7433_0_0j10 : SpanFeatureComponent (atomOwner ⟨7433,by decide⟩) 132 (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7433_valid endpointValue7434_valid endpointPass7433_10
theorem atomReplay7433 : Numerics.SpanFeatureBounds (atomOwner ⟨7433,by decide⟩) (atomSpan ⟨7433,by decide⟩) (atomLeft ⟨7433,by decide⟩) (atomRight ⟨7433,by decide⟩) := by
  have hs : atomSpan ⟨7433,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7433,by decide⟩ = (⟨3739041179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7433,by decide⟩ = (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7433_0_0j0
  · exact n7433_0_0j1
  · exact n7433_0_0j2
  · exact n7433_0_0j3
  · exact n7433_0_0j4
  · exact n7433_0_0j5
  · exact n7433_0_0j6
  · exact n7433_0_0j7
  · exact n7433_0_0j8
  · exact n7433_0_0j9
  · exact n7433_0_0j10
private theorem n7434_0_0j0 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t0
private theorem n7434_0_0j1 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t1
private theorem n7434_0_0j2 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t2
private theorem n7434_0_0j3 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t3
private theorem n7434_0_0j5 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t5
private theorem n7434_0_0j6 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7434_0_0v (fun _ => activeSpan132) n7434_0_0t6
private theorem n7434_0_0j7 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t7
private theorem n7434_0_0j8 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t8
private theorem n7434_0_0j9 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7434_0_0v (by simp) n7434_0_0t9
private theorem n7434_0_0j4 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7434_valid endpointValue7435_valid endpointPass7434_4
private theorem n7434_0_0j10 : SpanFeatureComponent (atomOwner ⟨7434,by decide⟩) 132 (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) (⟨93477517,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7434_valid endpointValue7435_valid endpointPass7434_10
theorem atomReplay7434 : Numerics.SpanFeatureBounds (atomOwner ⟨7434,by decide⟩) (atomSpan ⟨7434,by decide⟩) (atomLeft ⟨7434,by decide⟩) (atomRight ⟨7434,by decide⟩) := by
  have hs : atomSpan ⟨7434,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7434,by decide⟩ = (⟨1107872839,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7434,by decide⟩ = (⟨93477517,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7434_0_0j0
  · exact n7434_0_0j1
  · exact n7434_0_0j2
  · exact n7434_0_0j3
  · exact n7434_0_0j4
  · exact n7434_0_0j5
  · exact n7434_0_0j6
  · exact n7434_0_0j7
  · exact n7434_0_0j8
  · exact n7434_0_0j9
  · exact n7434_0_0j10
private theorem n7435_0_0j0 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t0
private theorem n7435_0_0j1 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t1
private theorem n7435_0_0j2 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t2
private theorem n7435_0_0j3 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t3
private theorem n7435_0_0j5 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t5
private theorem n7435_0_0j6 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7435_0_0v (fun _ => activeSpan132) n7435_0_0t6
private theorem n7435_0_0j7 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t7
private theorem n7435_0_0j8 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t8
private theorem n7435_0_0j9 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7435_0_0v (by simp) n7435_0_0t9
private theorem n7435_0_0j4 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7435_valid endpointValue7436_valid endpointPass7435_4
private theorem n7435_0_0j10 : SpanFeatureComponent (atomOwner ⟨7435,by decide⟩) 132 (⟨93477517,141557760,by decide,by decide⟩ : ℚ) (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7435_valid endpointValue7436_valid endpointPass7435_10
theorem atomReplay7435 : Numerics.SpanFeatureBounds (atomOwner ⟨7435,by decide⟩) (atomSpan ⟨7435,by decide⟩) (atomLeft ⟨7435,by decide⟩) (atomRight ⟨7435,by decide⟩) := by
  have hs : atomSpan ⟨7435,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7435,by decide⟩ = (⟨93477517,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7435,by decide⟩ = (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7435_0_0j0
  · exact n7435_0_0j1
  · exact n7435_0_0j2
  · exact n7435_0_0j3
  · exact n7435_0_0j4
  · exact n7435_0_0j5
  · exact n7435_0_0j6
  · exact n7435_0_0j7
  · exact n7435_0_0j8
  · exact n7435_0_0j9
  · exact n7435_0_0j10
private theorem n7436_0_0j0 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t0
private theorem n7436_0_0j1 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t1
private theorem n7436_0_0j2 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t2
private theorem n7436_0_0j3 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t3
private theorem n7436_0_0j5 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t5
private theorem n7436_0_0j6 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7436_0_0v (fun _ => activeSpan132) n7436_0_0t6
private theorem n7436_0_0j7 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t7
private theorem n7436_0_0j8 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t8
private theorem n7436_0_0j9 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7436_0_0v (by simp) n7436_0_0t9
private theorem n7436_0_0j4 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7436_valid endpointValue7437_valid endpointPass7436_4
private theorem n7436_0_0j10 : SpanFeatureComponent (atomOwner ⟨7436,by decide⟩) 132 (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) (⟨138487443,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7436_valid endpointValue7437_valid endpointPass7436_10
theorem atomReplay7436 : Numerics.SpanFeatureBounds (atomOwner ⟨7436,by decide⟩) (atomSpan ⟨7436,by decide⟩) (atomLeft ⟨7436,by decide⟩) (atomRight ⟨7436,by decide⟩) := by
  have hs : atomSpan ⟨7436,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7436,by decide⟩ = (⟨29913045787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7436,by decide⟩ = (⟨138487443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7436_0_0j0
  · exact n7436_0_0j1
  · exact n7436_0_0j2
  · exact n7436_0_0j3
  · exact n7436_0_0j4
  · exact n7436_0_0j5
  · exact n7436_0_0j6
  · exact n7436_0_0j7
  · exact n7436_0_0j8
  · exact n7436_0_0j9
  · exact n7436_0_0j10
private theorem n7437_0_0j0 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t0
private theorem n7437_0_0j1 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t1
private theorem n7437_0_0j2 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t2
private theorem n7437_0_0j3 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t3
private theorem n7437_0_0j5 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t5
private theorem n7437_0_0j6 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7437_0_0v (fun _ => activeSpan132) n7437_0_0t6
private theorem n7437_0_0j7 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t7
private theorem n7437_0_0j8 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t8
private theorem n7437_0_0j9 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7437_0_0v (by simp) n7437_0_0t9
private theorem n7437_0_0j4 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7437_valid endpointValue7438_valid endpointPass7437_4
private theorem n7437_0_0j10 : SpanFeatureComponent (atomOwner ⟨7437,by decide⟩) 132 (⟨138487443,209715200,by decide,by decide⟩ : ℚ) (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7437_valid endpointValue7438_valid endpointPass7437_10
theorem atomReplay7437 : Numerics.SpanFeatureBounds (atomOwner ⟨7437,by decide⟩) (atomSpan ⟨7437,by decide⟩) (atomLeft ⟨7437,by decide⟩) (atomRight ⟨7437,by decide⟩) := by
  have hs : atomSpan ⟨7437,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7437,by decide⟩ = (⟨138487443,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7437,by decide⟩ = (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7437_0_0j0
  · exact n7437_0_0j1
  · exact n7437_0_0j2
  · exact n7437_0_0j3
  · exact n7437_0_0j4
  · exact n7437_0_0j5
  · exact n7437_0_0j6
  · exact n7437_0_0j7
  · exact n7437_0_0j8
  · exact n7437_0_0j9
  · exact n7437_0_0j10
private theorem n7438_0_0j0 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t0
private theorem n7438_0_0j1 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t1
private theorem n7438_0_0j2 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t2
private theorem n7438_0_0j3 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t3
private theorem n7438_0_0j5 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t5
private theorem n7438_0_0j6 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7438_0_0v (fun _ => activeSpan132) n7438_0_0t6
private theorem n7438_0_0j7 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t7
private theorem n7438_0_0j8 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t8
private theorem n7438_0_0j9 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7438_0_0v (by simp) n7438_0_0t9
private theorem n7438_0_0j4 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7438_valid endpointValue7439_valid endpointPass7438_4
private theorem n7438_0_0j10 : SpanFeatureComponent (atomOwner ⟨7438,by decide⟩) 132 (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) (⟨1783,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7438_valid endpointValue7439_valid endpointPass7438_10
theorem atomReplay7438 : Numerics.SpanFeatureBounds (atomOwner ⟨7438,by decide⟩) (atomSpan ⟨7438,by decide⟩) (atomLeft ⟨7438,by decide⟩) (atomRight ⟨7438,by decide⟩) := by
  have hs : atomSpan ⟨7438,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7438,by decide⟩ = (⟨29913531137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7438,by decide⟩ = (⟨1783,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7438_0_0j0
  · exact n7438_0_0j1
  · exact n7438_0_0j2
  · exact n7438_0_0j3
  · exact n7438_0_0j4
  · exact n7438_0_0j5
  · exact n7438_0_0j6
  · exact n7438_0_0j7
  · exact n7438_0_0j8
  · exact n7438_0_0j9
  · exact n7438_0_0j10
private theorem n7439_0_0j0 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t0
private theorem n7439_0_0j1 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t1
private theorem n7439_0_0j2 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t2
private theorem n7439_0_0j3 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t3
private theorem n7439_0_0j5 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t5
private theorem n7439_0_0j6 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7439_0_0v (fun _ => activeSpan132) n7439_0_0t6
private theorem n7439_0_0j7 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t7
private theorem n7439_0_0j8 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t8
private theorem n7439_0_0j9 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7439_0_0v (by simp) n7439_0_0t9
private theorem n7439_0_0j4 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7439_valid endpointValue7440_valid endpointPass7439_4
private theorem n7439_0_0j10 : SpanFeatureComponent (atomOwner ⟨7439,by decide⟩) 132 (⟨1783,2700,by decide,by decide⟩ : ℚ) (⟨221585353,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7439_valid endpointValue7440_valid endpointPass7439_10
theorem atomReplay7439 : Numerics.SpanFeatureBounds (atomOwner ⟨7439,by decide⟩) (atomSpan ⟨7439,by decide⟩) (atomLeft ⟨7439,by decide⟩) (atomRight ⟨7439,by decide⟩) := by
  have hs : atomSpan ⟨7439,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7439,by decide⟩ = (⟨1783,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7439,by decide⟩ = (⟨221585353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7439_0_0j0
  · exact n7439_0_0j1
  · exact n7439_0_0j2
  · exact n7439_0_0j3
  · exact n7439_0_0j4
  · exact n7439_0_0j5
  · exact n7439_0_0j6
  · exact n7439_0_0j7
  · exact n7439_0_0j8
  · exact n7439_0_0j9
  · exact n7439_0_0j10
private theorem n7440_0_0j0 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t0
private theorem n7440_0_0j1 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t1
private theorem n7440_0_0j2 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t2
private theorem n7440_0_0j3 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t3
private theorem n7440_0_0j5 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t5
private theorem n7440_0_0j6 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7440_0_0v (fun _ => activeSpan132) n7440_0_0t6
private theorem n7440_0_0j7 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t7
private theorem n7440_0_0j8 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t8
private theorem n7440_0_0j9 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7440_0_0v (by simp) n7440_0_0t9
private theorem n7440_0_0j4 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7440_valid endpointValue7441_valid endpointPass7440_4
private theorem n7440_0_0j10 : SpanFeatureComponent (atomOwner ⟨7440,by decide⟩) 132 (⟨221585353,335544320,by decide,by decide⟩ : ℚ) (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7440_valid endpointValue7441_valid endpointPass7440_10
theorem atomReplay7440 : Numerics.SpanFeatureBounds (atomOwner ⟨7440,by decide⟩) (atomSpan ⟨7440,by decide⟩) (atomLeft ⟨7440,by decide⟩) (atomRight ⟨7440,by decide⟩) := by
  have hs : atomSpan ⟨7440,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7440,by decide⟩ = (⟨221585353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7440,by decide⟩ = (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7440_0_0j0
  · exact n7440_0_0j1
  · exact n7440_0_0j2
  · exact n7440_0_0j3
  · exact n7440_0_0j4
  · exact n7440_0_0j5
  · exact n7440_0_0j6
  · exact n7440_0_0j7
  · exact n7440_0_0j8
  · exact n7440_0_0j9
  · exact n7440_0_0j10
private theorem n7441_0_0j0 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t0
private theorem n7441_0_0j1 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t1
private theorem n7441_0_0j2 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t2
private theorem n7441_0_0j3 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t3
private theorem n7441_0_0j5 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t5
private theorem n7441_0_0j6 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7441_0_0v (fun _ => activeSpan132) n7441_0_0t6
private theorem n7441_0_0j7 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t7
private theorem n7441_0_0j8 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t8
private theorem n7441_0_0j9 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7441_0_0v (by simp) n7441_0_0t9
private theorem n7441_0_0j4 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7441_valid endpointValue7442_valid endpointPass7441_4
private theorem n7441_0_0j10 : SpanFeatureComponent (atomOwner ⟨7441,by decide⟩) 132 (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7441_valid endpointValue7442_valid endpointPass7441_10
theorem atomReplay7441 : Numerics.SpanFeatureBounds (atomOwner ⟨7441,by decide⟩) (atomSpan ⟨7441,by decide⟩) (atomLeft ⟨7441,by decide⟩) (atomRight ⟨7441,by decide⟩) := by
  have hs : atomSpan ⟨7441,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7441,by decide⟩ = (⟨3739283839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7441,by decide⟩ = (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7441_0_0j0
  · exact n7441_0_0j1
  · exact n7441_0_0j2
  · exact n7441_0_0j3
  · exact n7441_0_0j4
  · exact n7441_0_0j5
  · exact n7441_0_0j6
  · exact n7441_0_0j7
  · exact n7441_0_0j8
  · exact n7441_0_0j9
  · exact n7441_0_0j10
private theorem n7442_0_0j0 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t0
private theorem n7442_0_0j1 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t1
private theorem n7442_0_0j2 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t2
private theorem n7442_0_0j3 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t3
private theorem n7442_0_0j5 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t5
private theorem n7442_0_0j6 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7442_0_0v (fun _ => activeSpan132) n7442_0_0t6
private theorem n7442_0_0j7 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t7
private theorem n7442_0_0j8 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t8
private theorem n7442_0_0j9 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7442_0_0v (by simp) n7442_0_0t9
private theorem n7442_0_0j4 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7442_valid endpointValue7443_valid endpointPass7442_4
private theorem n7442_0_0j10 : SpanFeatureComponent (atomOwner ⟨7442,by decide⟩) 132 (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) (⟨17311789,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7442_valid endpointValue7443_valid endpointPass7442_10
theorem atomReplay7442 : Numerics.SpanFeatureBounds (atomOwner ⟨7442,by decide⟩) (atomSpan ⟨7442,by decide⟩) (atomLeft ⟨7442,by decide⟩) (atomRight ⟨7442,by decide⟩) := by
  have hs : atomSpan ⟨7442,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7442,by decide⟩ = (⟨29914520293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7442,by decide⟩ = (⟨17311789,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7442_0_0j0
  · exact n7442_0_0j1
  · exact n7442_0_0j2
  · exact n7442_0_0j3
  · exact n7442_0_0j4
  · exact n7442_0_0j5
  · exact n7442_0_0j6
  · exact n7442_0_0j7
  · exact n7442_0_0j8
  · exact n7442_0_0j9
  · exact n7442_0_0j10
private theorem n7443_0_0j0 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t0
private theorem n7443_0_0j1 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t1
private theorem n7443_0_0j2 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t2
private theorem n7443_0_0j3 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t3
private theorem n7443_0_0j5 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t5
private theorem n7443_0_0j6 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7443_0_0v (fun _ => activeSpan132) n7443_0_0t6
private theorem n7443_0_0j7 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t7
private theorem n7443_0_0j8 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t8
private theorem n7443_0_0j9 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7443_0_0v (by simp) n7443_0_0t9
private theorem n7443_0_0j4 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7443_valid endpointValue7444_valid endpointPass7443_4
private theorem n7443_0_0j10 : SpanFeatureComponent (atomOwner ⟨7443,by decide⟩) 132 (⟨17311789,26214400,by decide,by decide⟩ : ℚ) (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7443_valid endpointValue7444_valid endpointPass7443_10
theorem atomReplay7443 : Numerics.SpanFeatureBounds (atomOwner ⟨7443,by decide⟩) (atomSpan ⟨7443,by decide⟩) (atomLeft ⟨7443,by decide⟩) (atomRight ⟨7443,by decide⟩) := by
  have hs : atomSpan ⟨7443,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7443,by decide⟩ = (⟨17311789,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7443,by decide⟩ = (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7443_0_0j0
  · exact n7443_0_0j1
  · exact n7443_0_0j2
  · exact n7443_0_0j3
  · exact n7443_0_0j4
  · exact n7443_0_0j5
  · exact n7443_0_0j6
  · exact n7443_0_0j7
  · exact n7443_0_0j8
  · exact n7443_0_0j9
  · exact n7443_0_0j10
private theorem n7444_0_0j0 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t0
private theorem n7444_0_0j1 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t1
private theorem n7444_0_0j2 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t2
private theorem n7444_0_0j3 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t3
private theorem n7444_0_0j5 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t5
private theorem n7444_0_0j6 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7444_0_0v (fun _ => activeSpan132) n7444_0_0t6
private theorem n7444_0_0j7 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t7
private theorem n7444_0_0j8 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t8
private theorem n7444_0_0j9 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7444_0_0v (by simp) n7444_0_0t9
private theorem n7444_0_0j4 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7444_valid endpointValue7445_valid endpointPass7444_4
private theorem n7444_0_0j10 : SpanFeatureComponent (atomOwner ⟨7444,by decide⟩) 132 (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7444_valid endpointValue7445_valid endpointPass7444_10
theorem atomReplay7444 : Numerics.SpanFeatureBounds (atomOwner ⟨7444,by decide⟩) (atomSpan ⟨7444,by decide⟩) (atomLeft ⟨7444,by decide⟩) (atomRight ⟨7444,by decide⟩) := by
  have hs : atomSpan ⟨7444,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7444,by decide⟩ = (⟨29915024003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7444,by decide⟩ = (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7444_0_0j0
  · exact n7444_0_0j1
  · exact n7444_0_0j2
  · exact n7444_0_0j3
  · exact n7444_0_0j4
  · exact n7444_0_0j5
  · exact n7444_0_0j6
  · exact n7444_0_0j7
  · exact n7444_0_0j8
  · exact n7444_0_0j9
  · exact n7444_0_0j10
private theorem n7445_0_0j0 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t0
private theorem n7445_0_0j1 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t1
private theorem n7445_0_0j2 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t2
private theorem n7445_0_0j3 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t3
private theorem n7445_0_0j5 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t5
private theorem n7445_0_0j6 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7445_0_0v (fun _ => activeSpan132) n7445_0_0t6
private theorem n7445_0_0j7 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t7
private theorem n7445_0_0j8 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t8
private theorem n7445_0_0j9 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7445_0_0v (by simp) n7445_0_0t9
private theorem n7445_0_0j4 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7445_valid endpointValue7446_valid endpointPass7445_4
private theorem n7445_0_0j10 : SpanFeatureComponent (atomOwner ⟨7445,by decide⟩) 132 (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7445_valid endpointValue7446_valid endpointPass7445_10
theorem atomReplay7445 : Numerics.SpanFeatureBounds (atomOwner ⟨7445,by decide⟩) (atomSpan ⟨7445,by decide⟩) (atomLeft ⟨7445,by decide⟩) (atomRight ⟨7445,by decide⟩) := by
  have hs : atomSpan ⟨7445,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7445,by decide⟩ = (⟨747881953,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7445,by decide⟩ = (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7445_0_0j0
  · exact n7445_0_0j1
  · exact n7445_0_0j2
  · exact n7445_0_0j3
  · exact n7445_0_0j4
  · exact n7445_0_0j5
  · exact n7445_0_0j6
  · exact n7445_0_0j7
  · exact n7445_0_0j8
  · exact n7445_0_0j9
  · exact n7445_0_0j10
private theorem n7446_0_0j0 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t0
private theorem n7446_0_0j1 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t1
private theorem n7446_0_0j2 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t2
private theorem n7446_0_0j3 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t3
private theorem n7446_0_0j5 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t5
private theorem n7446_0_0j6 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7446_0_0v (fun _ => activeSpan132) n7446_0_0t6
private theorem n7446_0_0j7 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t7
private theorem n7446_0_0j8 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t8
private theorem n7446_0_0j9 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7446_0_0v (by simp) n7446_0_0t9
private theorem n7446_0_0j4 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7446_valid endpointValue7447_valid endpointPass7446_4
private theorem n7446_0_0j10 : SpanFeatureComponent (atomOwner ⟨7446,by decide⟩) 132 (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) (⟨58429279,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7446_valid endpointValue7447_valid endpointPass7446_10
theorem atomReplay7446 : Numerics.SpanFeatureBounds (atomOwner ⟨7446,by decide⟩) (atomSpan ⟨7446,by decide⟩) (atomLeft ⟨7446,by decide⟩) (atomRight ⟨7446,by decide⟩) := by
  have hs : atomSpan ⟨7446,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7446,by decide⟩ = (⟨1107982731,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7446,by decide⟩ = (⟨58429279,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7446_0_0j0
  · exact n7446_0_0j1
  · exact n7446_0_0j2
  · exact n7446_0_0j3
  · exact n7446_0_0j4
  · exact n7446_0_0j5
  · exact n7446_0_0j6
  · exact n7446_0_0j7
  · exact n7446_0_0j8
  · exact n7446_0_0j9
  · exact n7446_0_0j10
private theorem n7447_0_0j0 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t0
private theorem n7447_0_0j1 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t1
private theorem n7447_0_0j2 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t2
private theorem n7447_0_0j3 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t3
private theorem n7447_0_0j5 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t5
private theorem n7447_0_0j6 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7447_0_0v (fun _ => activeSpan132) n7447_0_0t6
private theorem n7447_0_0j7 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t7
private theorem n7447_0_0j8 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t8
private theorem n7447_0_0j9 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7447_0_0v (by simp) n7447_0_0t9
private theorem n7447_0_0j4 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7447_valid endpointValue7448_valid endpointPass7447_4
private theorem n7447_0_0j10 : SpanFeatureComponent (atomOwner ⟨7447,by decide⟩) 132 (⟨58429279,88473600,by decide,by decide⟩ : ℚ) (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7447_valid endpointValue7448_valid endpointPass7447_10
theorem atomReplay7447 : Numerics.SpanFeatureBounds (atomOwner ⟨7447,by decide⟩) (atomSpan ⟨7447,by decide⟩) (atomLeft ⟨7447,by decide⟩) (atomRight ⟨7447,by decide⟩) := by
  have hs : atomSpan ⟨7447,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7447,by decide⟩ = (⟨58429279,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7447,by decide⟩ = (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7447_0_0j0
  · exact n7447_0_0j1
  · exact n7447_0_0j2
  · exact n7447_0_0j3
  · exact n7447_0_0j4
  · exact n7447_0_0j5
  · exact n7447_0_0j6
  · exact n7447_0_0j7
  · exact n7447_0_0j8
  · exact n7447_0_0j9
  · exact n7447_0_0j10
private theorem n7448_0_0j0 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t0
private theorem n7448_0_0j1 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t1
private theorem n7448_0_0j2 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t2
private theorem n7448_0_0j3 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t3
private theorem n7448_0_0j5 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t5
private theorem n7448_0_0j6 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7448_0_0v (fun _ => activeSpan132) n7448_0_0t6
private theorem n7448_0_0j7 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t7
private theorem n7448_0_0j8 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t8
private theorem n7448_0_0j9 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7448_0_0v (by simp) n7448_0_0t9
private theorem n7448_0_0j4 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7448_valid endpointValue7449_valid endpointPass7448_4
private theorem n7448_0_0j10 : SpanFeatureComponent (atomOwner ⟨7448,by decide⟩) 132 (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) (⟨138501433,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7448_valid endpointValue7449_valid endpointPass7448_10
theorem atomReplay7448 : Numerics.SpanFeatureBounds (atomOwner ⟨7448,by decide⟩) (atomSpan ⟨7448,by decide⟩) (atomLeft ⟨7448,by decide⟩) (atomRight ⟨7448,by decide⟩) := by
  have hs : atomSpan ⟨7448,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7448,by decide⟩ = (⟨29916049447,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7448,by decide⟩ = (⟨138501433,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7448_0_0j0
  · exact n7448_0_0j1
  · exact n7448_0_0j2
  · exact n7448_0_0j3
  · exact n7448_0_0j4
  · exact n7448_0_0j5
  · exact n7448_0_0j6
  · exact n7448_0_0j7
  · exact n7448_0_0j8
  · exact n7448_0_0j9
  · exact n7448_0_0j10
private theorem n7449_0_0j0 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t0
private theorem n7449_0_0j1 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t1
private theorem n7449_0_0j2 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t2
private theorem n7449_0_0j3 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t3
private theorem n7449_0_0j5 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t5
private theorem n7449_0_0j6 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7449_0_0v (fun _ => activeSpan132) n7449_0_0t6
private theorem n7449_0_0j7 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t7
private theorem n7449_0_0j8 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t8
private theorem n7449_0_0j9 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7449_0_0v (by simp) n7449_0_0t9
private theorem n7449_0_0j4 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7449_valid endpointValue7450_valid endpointPass7449_4
private theorem n7449_0_0j10 : SpanFeatureComponent (atomOwner ⟨7449,by decide⟩) 132 (⟨138501433,209715200,by decide,by decide⟩ : ℚ) (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7449_valid endpointValue7450_valid endpointPass7449_10
theorem atomReplay7449 : Numerics.SpanFeatureBounds (atomOwner ⟨7449,by decide⟩) (atomSpan ⟨7449,by decide⟩) (atomLeft ⟨7449,by decide⟩) (atomRight ⟨7449,by decide⟩) := by
  have hs : atomSpan ⟨7449,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7449,by decide⟩ = (⟨138501433,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7449,by decide⟩ = (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7449_0_0j0
  · exact n7449_0_0j1
  · exact n7449_0_0j2
  · exact n7449_0_0j3
  · exact n7449_0_0j4
  · exact n7449_0_0j5
  · exact n7449_0_0j6
  · exact n7449_0_0j7
  · exact n7449_0_0j8
  · exact n7449_0_0j9
  · exact n7449_0_0j10
private theorem n7450_0_0j0 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t0
private theorem n7450_0_0j1 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t1
private theorem n7450_0_0j2 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t2
private theorem n7450_0_0j3 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t3
private theorem n7450_0_0j5 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t5
private theorem n7450_0_0j6 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7450_0_0v (fun _ => activeSpan132) n7450_0_0t6
private theorem n7450_0_0j7 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t7
private theorem n7450_0_0j8 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t8
private theorem n7450_0_0j9 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7450_0_0v (by simp) n7450_0_0t9
private theorem n7450_0_0j4 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7450_valid endpointValue7451_valid endpointPass7450_4
private theorem n7450_0_0j10 : SpanFeatureComponent (atomOwner ⟨7450,by decide⟩) 132 (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) (⟨467450533,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7450_valid endpointValue7451_valid endpointPass7450_10
theorem atomReplay7450 : Numerics.SpanFeatureBounds (atomOwner ⟨7450,by decide⟩) (atomSpan ⟨7450,by decide⟩) (atomLeft ⟨7450,by decide⟩) (atomRight ⟨7450,by decide⟩) := by
  have hs : atomSpan ⟨7450,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7450,by decide⟩ = (⟨5983314217,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7450,by decide⟩ = (⟨467450533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7450_0_0j0
  · exact n7450_0_0j1
  · exact n7450_0_0j2
  · exact n7450_0_0j3
  · exact n7450_0_0j4
  · exact n7450_0_0j5
  · exact n7450_0_0j6
  · exact n7450_0_0j7
  · exact n7450_0_0j8
  · exact n7450_0_0j9
  · exact n7450_0_0j10
private theorem n7451_0_0j0 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t0
private theorem n7451_0_0j1 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t1
private theorem n7451_0_0j2 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t2
private theorem n7451_0_0j3 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t3
private theorem n7451_0_0j5 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t5
private theorem n7451_0_0j6 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7451_0_0v (fun _ => activeSpan132) n7451_0_0t6
private theorem n7451_0_0j7 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t7
private theorem n7451_0_0j8 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t8
private theorem n7451_0_0j9 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7451_0_0v (by simp) n7451_0_0t9
private theorem n7451_0_0j4 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7451_valid endpointValue7452_valid endpointPass7451_4
private theorem n7451_0_0j10 : SpanFeatureComponent (atomOwner ⟨7451,by decide⟩) 132 (⟨467450533,707788800,by decide,by decide⟩ : ℚ) (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7451_valid endpointValue7452_valid endpointPass7451_10
theorem atomReplay7451 : Numerics.SpanFeatureBounds (atomOwner ⟨7451,by decide⟩) (atomSpan ⟨7451,by decide⟩) (atomLeft ⟨7451,by decide⟩) (atomRight ⟨7451,by decide⟩) := by
  have hs : atomSpan ⟨7451,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7451,by decide⟩ = (⟨467450533,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7451,by decide⟩ = (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7451_0_0j0
  · exact n7451_0_0j1
  · exact n7451_0_0j2
  · exact n7451_0_0j3
  · exact n7451_0_0j4
  · exact n7451_0_0j5
  · exact n7451_0_0j6
  · exact n7451_0_0j7
  · exact n7451_0_0j8
  · exact n7451_0_0j9
  · exact n7451_0_0j10
private theorem n7452_0_0j0 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t0
private theorem n7452_0_0j1 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t1
private theorem n7452_0_0j2 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t2
private theorem n7452_0_0j3 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t3
private theorem n7452_0_0j5 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t5
private theorem n7452_0_0j6 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7452_0_0v (fun _ => activeSpan132) n7452_0_0t6
private theorem n7452_0_0j7 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t7
private theorem n7452_0_0j8 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t8
private theorem n7452_0_0j9 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7452_0_0v (by simp) n7452_0_0t9
private theorem n7452_0_0j4 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7452_valid endpointValue7453_valid endpointPass7452_4
private theorem n7452_0_0j10 : SpanFeatureComponent (atomOwner ⟨7452,by decide⟩) 132 (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7452_valid endpointValue7453_valid endpointPass7452_10
theorem atomReplay7452 : Numerics.SpanFeatureBounds (atomOwner ⟨7452,by decide⟩) (atomSpan ⟨7452,by decide⟩) (atomLeft ⟨7452,by decide⟩) (atomRight ⟨7452,by decide⟩) := by
  have hs : atomSpan ⟨7452,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7452,by decide⟩ = (⟨1108040689,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7452,by decide⟩ = (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7452_0_0j0
  · exact n7452_0_0j1
  · exact n7452_0_0j2
  · exact n7452_0_0j3
  · exact n7452_0_0j4
  · exact n7452_0_0j5
  · exact n7452_0_0j6
  · exact n7452_0_0j7
  · exact n7452_0_0j8
  · exact n7452_0_0j9
  · exact n7452_0_0j10
private theorem n7453_0_0j0 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t0
private theorem n7453_0_0j1 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t1
private theorem n7453_0_0j2 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t2
private theorem n7453_0_0j3 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t3
private theorem n7453_0_0j5 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t5
private theorem n7453_0_0j6 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7453_0_0v (fun _ => activeSpan132) n7453_0_0t6
private theorem n7453_0_0j7 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t7
private theorem n7453_0_0j8 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t8
private theorem n7453_0_0j9 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7453_0_0v (by simp) n7453_0_0t9
private theorem n7453_0_0j4 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7453_valid endpointValue7454_valid endpointPass7453_4
private theorem n7453_0_0j10 : SpanFeatureComponent (atomOwner ⟨7453,by decide⟩) 132 (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7453_valid endpointValue7454_valid endpointPass7453_10
theorem atomReplay7453 : Numerics.SpanFeatureBounds (atomOwner ⟨7453,by decide⟩) (atomSpan ⟨7453,by decide⟩) (atomLeft ⟨7453,by decide⟩) (atomRight ⟨7453,by decide⟩) := by
  have hs : atomSpan ⟨7453,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7453,by decide⟩ = (⟨3739670569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7453,by decide⟩ = (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7453_0_0j0
  · exact n7453_0_0j1
  · exact n7453_0_0j2
  · exact n7453_0_0j3
  · exact n7453_0_0j4
  · exact n7453_0_0j5
  · exact n7453_0_0j6
  · exact n7453_0_0j7
  · exact n7453_0_0j8
  · exact n7453_0_0j9
  · exact n7453_0_0j10
private theorem n7454_0_0j0 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t0
private theorem n7454_0_0j1 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t1
private theorem n7454_0_0j2 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t2
private theorem n7454_0_0j3 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t3
private theorem n7454_0_0j5 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t5
private theorem n7454_0_0j6 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7454_0_0v (fun _ => activeSpan132) n7454_0_0t6
private theorem n7454_0_0j7 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t7
private theorem n7454_0_0j8 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t8
private theorem n7454_0_0j9 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7454_0_0v (by simp) n7454_0_0t9
private theorem n7454_0_0j4 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7454_valid endpointValue7455_valid endpointPass7454_4
private theorem n7454_0_0j10 : SpanFeatureComponent (atomOwner ⟨7454,by decide⟩) 132 (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) (⟨10821,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7454_valid endpointValue7455_valid endpointPass7454_10
theorem atomReplay7454 : Numerics.SpanFeatureBounds (atomOwner ⟨7454,by decide⟩) (atomSpan ⟨7454,by decide⟩) (atomLeft ⟨7454,by decide⟩) (atomRight ⟨7454,by decide⟩) := by
  have hs : atomSpan ⟨7454,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7454,by decide⟩ = (⟨29917631953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7454,by decide⟩ = (⟨10821,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7454_0_0j0
  · exact n7454_0_0j1
  · exact n7454_0_0j2
  · exact n7454_0_0j3
  · exact n7454_0_0j4
  · exact n7454_0_0j5
  · exact n7454_0_0j6
  · exact n7454_0_0j7
  · exact n7454_0_0j8
  · exact n7454_0_0j9
  · exact n7454_0_0j10
private theorem n7455_0_0j0 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t0
private theorem n7455_0_0j1 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t1
private theorem n7455_0_0j2 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t2
private theorem n7455_0_0j3 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t3
private theorem n7455_0_0j5 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t5
private theorem n7455_0_0j6 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7455_0_0v (fun _ => activeSpan132) n7455_0_0t6
private theorem n7455_0_0j7 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t7
private theorem n7455_0_0j8 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t8
private theorem n7455_0_0j9 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7455_0_0v (by simp) n7455_0_0t9
private theorem n7455_0_0j4 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7455_valid endpointValue7456_valid endpointPass7455_4
private theorem n7455_0_0j10 : SpanFeatureComponent (atomOwner ⟨7455,by decide⟩) 132 (⟨10821,16384,by decide,by decide⟩ : ℚ) (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7455_valid endpointValue7456_valid endpointPass7455_10
theorem atomReplay7455 : Numerics.SpanFeatureBounds (atomOwner ⟨7455,by decide⟩) (atomSpan ⟨7455,by decide⟩) (atomLeft ⟨7455,by decide⟩) (atomRight ⟨7455,by decide⟩) := by
  have hs : atomSpan ⟨7455,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7455,by decide⟩ = (⟨10821,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7455,by decide⟩ = (⟨29918171087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7455_0_0j0
  · exact n7455_0_0j1
  · exact n7455_0_0j2
  · exact n7455_0_0j3
  · exact n7455_0_0j4
  · exact n7455_0_0j5
  · exact n7455_0_0j6
  · exact n7455_0_0j7
  · exact n7455_0_0j8
  · exact n7455_0_0j9
  · exact n7455_0_0j10

theorem replayPart232 : CoversIndices AtomReplayed 7424 7456 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7424 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7424
  · intro h
    exact atomReplay7425
  · intro h
    exact atomReplay7426
  · intro h
    exact atomReplay7427
  · intro h
    exact atomReplay7428
  · intro h
    exact atomReplay7429
  · intro h
    exact atomReplay7430
  · intro h
    exact atomReplay7431
  · intro h
    exact atomReplay7432
  · intro h
    exact atomReplay7433
  · intro h
    exact atomReplay7434
  · intro h
    exact atomReplay7435
  · intro h
    exact atomReplay7436
  · intro h
    exact atomReplay7437
  · intro h
    exact atomReplay7438
  · intro h
    exact atomReplay7439
  · intro h
    exact atomReplay7440
  · intro h
    exact atomReplay7441
  · intro h
    exact atomReplay7442
  · intro h
    exact atomReplay7443
  · intro h
    exact atomReplay7444
  · intro h
    exact atomReplay7445
  · intro h
    exact atomReplay7446
  · intro h
    exact atomReplay7447
  · intro h
    exact atomReplay7448
  · intro h
    exact atomReplay7449
  · intro h
    exact atomReplay7450
  · intro h
    exact atomReplay7451
  · intro h
    exact atomReplay7452
  · intro h
    exact atomReplay7453
  · intro h
    exact atomReplay7454
  · intro h
    exact atomReplay7455
end Frankl.CertificateFeature
