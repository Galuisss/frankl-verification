import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part116
import Frankl.CertificateFeatureReplay.Part114
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3712_0_0j0 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t0
private theorem n3712_0_0j1 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t1
private theorem n3712_0_0j2 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t2
private theorem n3712_0_0j3 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t3
private theorem n3712_0_0j5 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t5
private theorem n3712_0_0j6 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3712_0_0v (fun _ => activeSpan126) n3712_0_0t6
private theorem n3712_0_0j7 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t7
private theorem n3712_0_0j8 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t8
private theorem n3712_0_0j9 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3712_0_0v (by simp) n3712_0_0t9
private theorem n3712_0_0j4 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3712_valid endpointValue3713_valid endpointPass3712_4
private theorem n3712_0_0j10 : SpanFeatureComponent (atomOwner ⟨3712,by decide⟩) 126 (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) (⟨55812743,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3712_valid endpointValue3713_valid endpointPass3712_10
theorem atomReplay3712 : Numerics.SpanFeatureBounds (atomOwner ⟨3712,by decide⟩) (atomSpan ⟨3712,by decide⟩) (atomLeft ⟨3712,by decide⟩) (atomRight ⟨3712,by decide⟩) := by
  have hs : atomSpan ⟨3712,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3712,by decide⟩ = (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3712,by decide⟩ = (⟨55812743,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3712_0_0j0
  · exact n3712_0_0j1
  · exact n3712_0_0j2
  · exact n3712_0_0j3
  · exact n3712_0_0j4
  · exact n3712_0_0j5
  · exact n3712_0_0j6
  · exact n3712_0_0j7
  · exact n3712_0_0j8
  · exact n3712_0_0j9
  · exact n3712_0_0j10
private theorem n3713_0_0j0 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t0
private theorem n3713_0_0j1 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t1
private theorem n3713_0_0j2 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t2
private theorem n3713_0_0j3 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t3
private theorem n3713_0_0j5 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t5
private theorem n3713_0_0j6 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3713_0_0v (fun _ => activeSpan126) n3713_0_0t6
private theorem n3713_0_0j7 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t7
private theorem n3713_0_0j8 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t8
private theorem n3713_0_0j9 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3713_0_0v (by simp) n3713_0_0t9
private theorem n3713_0_0j4 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3713_valid endpointValue3714_valid endpointPass3713_4
private theorem n3713_0_0j10 : SpanFeatureComponent (atomOwner ⟨3713,by decide⟩) 126 (⟨55812743,88473600,by decide,by decide⟩ : ℚ) (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3713_valid endpointValue3714_valid endpointPass3713_10
theorem atomReplay3713 : Numerics.SpanFeatureBounds (atomOwner ⟨3713,by decide⟩) (atomSpan ⟨3713,by decide⟩) (atomLeft ⟨3713,by decide⟩) (atomRight ⟨3713,by decide⟩) := by
  have hs : atomSpan ⟨3713,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3713,by decide⟩ = (⟨55812743,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3713,by decide⟩ = (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3713_0_0j0
  · exact n3713_0_0j1
  · exact n3713_0_0j2
  · exact n3713_0_0j3
  · exact n3713_0_0j4
  · exact n3713_0_0j5
  · exact n3713_0_0j6
  · exact n3713_0_0j7
  · exact n3713_0_0j8
  · exact n3713_0_0j9
  · exact n3713_0_0j10
private theorem n3714_0_0j0 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t0
private theorem n3714_0_0j1 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t1
private theorem n3714_0_0j2 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t2
private theorem n3714_0_0j3 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t3
private theorem n3714_0_0j5 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t5
private theorem n3714_0_0j6 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3714_0_0v (fun _ => activeSpan126) n3714_0_0t6
private theorem n3714_0_0j7 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t7
private theorem n3714_0_0j8 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t8
private theorem n3714_0_0j9 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3714_0_0v (by simp) n3714_0_0t9
private theorem n3714_0_0j4 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3714_valid endpointValue3715_valid endpointPass3714_4
private theorem n3714_0_0j10 : SpanFeatureComponent (atomOwner ⟨3714,by decide⟩) 126 (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3714_valid endpointValue3715_valid endpointPass3714_10
theorem atomReplay3714 : Numerics.SpanFeatureBounds (atomOwner ⟨3714,by decide⟩) (atomSpan ⟨3714,by decide⟩) (atomLeft ⟨3714,by decide⟩) (atomRight ⟨3714,by decide⟩) := by
  have hs : atomSpan ⟨3714,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3714,by decide⟩ = (⟨1058387621,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3714,by decide⟩ = (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3714_0_0j0
  · exact n3714_0_0j1
  · exact n3714_0_0j2
  · exact n3714_0_0j3
  · exact n3714_0_0j4
  · exact n3714_0_0j5
  · exact n3714_0_0j6
  · exact n3714_0_0j7
  · exact n3714_0_0j8
  · exact n3714_0_0j9
  · exact n3714_0_0j10
private theorem n3715_0_0j0 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t0
private theorem n3715_0_0j1 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t1
private theorem n3715_0_0j2 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t2
private theorem n3715_0_0j3 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t3
private theorem n3715_0_0j5 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t5
private theorem n3715_0_0j6 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3715_0_0v (fun _ => activeSpan126) n3715_0_0t6
private theorem n3715_0_0j7 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t7
private theorem n3715_0_0j8 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t8
private theorem n3715_0_0j9 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3715_0_0v (by simp) n3715_0_0t9
private theorem n3715_0_0j4 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3715_valid endpointValue3716_valid endpointPass3715_4
private theorem n3715_0_0j10 : SpanFeatureComponent (atomOwner ⟨3715,by decide⟩) 126 (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3715_valid endpointValue3716_valid endpointPass3715_10
theorem atomReplay3715 : Numerics.SpanFeatureBounds (atomOwner ⟨3715,by decide⟩) (atomSpan ⟨3715,by decide⟩) (atomLeft ⟨3715,by decide⟩) (atomRight ⟨3715,by decide⟩) := by
  have hs : atomSpan ⟨3715,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3715,by decide⟩ = (⟨3572101027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3715,by decide⟩ = (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3715_0_0j0
  · exact n3715_0_0j1
  · exact n3715_0_0j2
  · exact n3715_0_0j3
  · exact n3715_0_0j4
  · exact n3715_0_0j5
  · exact n3715_0_0j6
  · exact n3715_0_0j7
  · exact n3715_0_0j8
  · exact n3715_0_0j9
  · exact n3715_0_0j10
private theorem n3716_0_0j0 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t0
private theorem n3716_0_0j1 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t1
private theorem n3716_0_0j2 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t2
private theorem n3716_0_0j3 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t3
private theorem n3716_0_0j5 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t5
private theorem n3716_0_0j6 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3716_0_0v (fun _ => activeSpan126) n3716_0_0t6
private theorem n3716_0_0j7 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t7
private theorem n3716_0_0j8 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t8
private theorem n3716_0_0j9 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3716_0_0v (by simp) n3716_0_0t9
private theorem n3716_0_0j4 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3716_valid endpointValue3717_valid endpointPass3716_4
private theorem n3716_0_0j10 : SpanFeatureComponent (atomOwner ⟨3716,by decide⟩) 126 (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) (⟨16537903,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3716_valid endpointValue3717_valid endpointPass3716_10
theorem atomReplay3716 : Numerics.SpanFeatureBounds (atomOwner ⟨3716,by decide⟩) (atomSpan ⟨3716,by decide⟩) (atomLeft ⟨3716,by decide⟩) (atomRight ⟨3716,by decide⟩) := by
  have hs : atomSpan ⟨3716,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3716,by decide⟩ = (⟨28577151757,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3716,by decide⟩ = (⟨16537903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3716_0_0j0
  · exact n3716_0_0j1
  · exact n3716_0_0j2
  · exact n3716_0_0j3
  · exact n3716_0_0j4
  · exact n3716_0_0j5
  · exact n3716_0_0j6
  · exact n3716_0_0j7
  · exact n3716_0_0j8
  · exact n3716_0_0j9
  · exact n3716_0_0j10
private theorem n3717_0_0j0 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t0
private theorem n3717_0_0j1 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t1
private theorem n3717_0_0j2 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t2
private theorem n3717_0_0j3 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t3
private theorem n3717_0_0j5 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t5
private theorem n3717_0_0j6 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3717_0_0v (fun _ => activeSpan126) n3717_0_0t6
private theorem n3717_0_0j7 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t7
private theorem n3717_0_0j8 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t8
private theorem n3717_0_0j9 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3717_0_0v (by simp) n3717_0_0t9
private theorem n3717_0_0j4 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3717_valid endpointValue3718_valid endpointPass3717_4
private theorem n3717_0_0j10 : SpanFeatureComponent (atomOwner ⟨3717,by decide⟩) 126 (⟨16537903,26214400,by decide,by decide⟩ : ℚ) (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3717_valid endpointValue3718_valid endpointPass3717_10
theorem atomReplay3717 : Numerics.SpanFeatureBounds (atomOwner ⟨3717,by decide⟩) (atomSpan ⟨3717,by decide⟩) (atomLeft ⟨3717,by decide⟩) (atomRight ⟨3717,by decide⟩) := by
  have hs : atomSpan ⟨3717,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3717,by decide⟩ = (⟨16537903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3717,by decide⟩ = (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3717_0_0j0
  · exact n3717_0_0j1
  · exact n3717_0_0j2
  · exact n3717_0_0j3
  · exact n3717_0_0j4
  · exact n3717_0_0j5
  · exact n3717_0_0j6
  · exact n3717_0_0j7
  · exact n3717_0_0j8
  · exact n3717_0_0j9
  · exact n3717_0_0j10
private theorem n3718_0_0j0 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t0
private theorem n3718_0_0j1 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t1
private theorem n3718_0_0j2 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t2
private theorem n3718_0_0j3 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t3
private theorem n3718_0_0j5 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t5
private theorem n3718_0_0j6 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3718_0_0v (fun _ => activeSpan126) n3718_0_0t6
private theorem n3718_0_0j7 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t7
private theorem n3718_0_0j8 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t8
private theorem n3718_0_0j9 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3718_0_0v (by simp) n3718_0_0t9
private theorem n3718_0_0j4 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3718_valid endpointValue3719_valid endpointPass3718_4
private theorem n3718_0_0j10 : SpanFeatureComponent (atomOwner ⟨3718,by decide⟩) 126 (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3718_valid endpointValue3719_valid endpointPass3718_10
theorem atomReplay3718 : Numerics.SpanFeatureBounds (atomOwner ⟨3718,by decide⟩) (atomSpan ⟨3718,by decide⟩) (atomLeft ⟨3718,by decide⟩) (atomRight ⟨3718,by decide⟩) := by
  have hs : atomSpan ⟨3718,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3718,by decide⟩ = (⟨28577842091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3718,by decide⟩ = (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3718_0_0j0
  · exact n3718_0_0j1
  · exact n3718_0_0j2
  · exact n3718_0_0j3
  · exact n3718_0_0j4
  · exact n3718_0_0j5
  · exact n3718_0_0j6
  · exact n3718_0_0j7
  · exact n3718_0_0j8
  · exact n3718_0_0j9
  · exact n3718_0_0j10
private theorem n3719_0_0j0 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t0
private theorem n3719_0_0j1 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t1
private theorem n3719_0_0j2 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t2
private theorem n3719_0_0j3 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t3
private theorem n3719_0_0j5 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t5
private theorem n3719_0_0j6 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3719_0_0v (fun _ => activeSpan126) n3719_0_0t6
private theorem n3719_0_0j7 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t7
private theorem n3719_0_0j8 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t8
private theorem n3719_0_0j9 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3719_0_0v (by simp) n3719_0_0t9
private theorem n3719_0_0j4 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3719_valid endpointValue3720_valid endpointPass3719_4
private theorem n3719_0_0j10 : SpanFeatureComponent (atomOwner ⟨3719,by decide⟩) 126 (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3719_valid endpointValue3720_valid endpointPass3719_10
theorem atomReplay3719 : Numerics.SpanFeatureBounds (atomOwner ⟨3719,by decide⟩) (atomSpan ⟨3719,by decide⟩) (atomLeft ⟨3719,by decide⟩) (atomRight ⟨3719,by decide⟩) := by
  have hs : atomSpan ⟨3719,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3719,by decide⟩ = (⟨3572273609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3719,by decide⟩ = (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3719_0_0j0
  · exact n3719_0_0j1
  · exact n3719_0_0j2
  · exact n3719_0_0j3
  · exact n3719_0_0j4
  · exact n3719_0_0j5
  · exact n3719_0_0j6
  · exact n3719_0_0j7
  · exact n3719_0_0j8
  · exact n3719_0_0j9
  · exact n3719_0_0j10
private theorem n3720_0_0j0 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t0
private theorem n3720_0_0j1 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t1
private theorem n3720_0_0j2 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t2
private theorem n3720_0_0j3 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t3
private theorem n3720_0_0j5 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t5
private theorem n3720_0_0j6 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3720_0_0v (fun _ => activeSpan126) n3720_0_0t6
private theorem n3720_0_0j7 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t7
private theorem n3720_0_0j8 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t8
private theorem n3720_0_0j9 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3720_0_0v (by simp) n3720_0_0t9
private theorem n3720_0_0j4 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3720_valid endpointValue3721_valid endpointPass3720_4
private theorem n3720_0_0j10 : SpanFeatureComponent (atomOwner ⟨3720,by decide⟩) 126 (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) (⟨6977267,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3720_valid endpointValue3721_valid endpointPass3720_10
theorem atomReplay3720 : Numerics.SpanFeatureBounds (atomOwner ⟨3720,by decide⟩) (atomSpan ⟨3720,by decide⟩) (atomLeft ⟨3720,by decide⟩) (atomRight ⟨3720,by decide⟩) := by
  have hs : atomSpan ⟨3720,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3720,by decide⟩ = (⟨1058464323,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3720,by decide⟩ = (⟨6977267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3720_0_0j0
  · exact n3720_0_0j1
  · exact n3720_0_0j2
  · exact n3720_0_0j3
  · exact n3720_0_0j4
  · exact n3720_0_0j5
  · exact n3720_0_0j6
  · exact n3720_0_0j7
  · exact n3720_0_0j8
  · exact n3720_0_0j9
  · exact n3720_0_0j10
private theorem n3721_0_0j0 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t0
private theorem n3721_0_0j1 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t1
private theorem n3721_0_0j2 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t2
private theorem n3721_0_0j3 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t3
private theorem n3721_0_0j5 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t5
private theorem n3721_0_0j6 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3721_0_0v (fun _ => activeSpan126) n3721_0_0t6
private theorem n3721_0_0j7 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t7
private theorem n3721_0_0j8 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t8
private theorem n3721_0_0j9 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3721_0_0v (by simp) n3721_0_0t9
private theorem n3721_0_0j4 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3721_valid endpointValue3722_valid endpointPass3721_4
private theorem n3721_0_0j10 : SpanFeatureComponent (atomOwner ⟨3721,by decide⟩) 126 (⟨6977267,11059200,by decide,by decide⟩ : ℚ) (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3721_valid endpointValue3722_valid endpointPass3721_10
theorem atomReplay3721 : Numerics.SpanFeatureBounds (atomOwner ⟨3721,by decide⟩) (atomSpan ⟨3721,by decide⟩) (atomLeft ⟨3721,by decide⟩) (atomRight ⟨3721,by decide⟩) := by
  have hs : atomSpan ⟨3721,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3721,by decide⟩ = (⟨6977267,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3721,by decide⟩ = (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3721_0_0j0
  · exact n3721_0_0j1
  · exact n3721_0_0j2
  · exact n3721_0_0j3
  · exact n3721_0_0j4
  · exact n3721_0_0j5
  · exact n3721_0_0j6
  · exact n3721_0_0j7
  · exact n3721_0_0j8
  · exact n3721_0_0j9
  · exact n3721_0_0j10
private theorem n3722_0_0j0 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t0
private theorem n3722_0_0j1 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t1
private theorem n3722_0_0j2 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t2
private theorem n3722_0_0j3 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t3
private theorem n3722_0_0j5 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t5
private theorem n3722_0_0j6 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3722_0_0v (fun _ => activeSpan126) n3722_0_0t6
private theorem n3722_0_0j7 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t7
private theorem n3722_0_0j8 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t8
private theorem n3722_0_0j9 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3722_0_0v (by simp) n3722_0_0t9
private theorem n3722_0_0j4 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3722_valid endpointValue3723_valid endpointPass3722_4
private theorem n3722_0_0j10 : SpanFeatureComponent (atomOwner ⟨3722,by decide⟩) 126 (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) (⟨132312901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3722_valid endpointValue3723_valid endpointPass3722_10
theorem atomReplay3722 : Numerics.SpanFeatureBounds (atomOwner ⟨3722,by decide⟩) (atomSpan ⟨3722,by decide⟩) (atomLeft ⟨3722,by decide⟩) (atomRight ⟨3722,by decide⟩) := by
  have hs : atomSpan ⟨3722,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3722,by decide⟩ = (⟨28579235599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3722,by decide⟩ = (⟨132312901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3722_0_0j0
  · exact n3722_0_0j1
  · exact n3722_0_0j2
  · exact n3722_0_0j3
  · exact n3722_0_0j4
  · exact n3722_0_0j5
  · exact n3722_0_0j6
  · exact n3722_0_0j7
  · exact n3722_0_0j8
  · exact n3722_0_0j9
  · exact n3722_0_0j10
private theorem n3723_0_0j0 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t0
private theorem n3723_0_0j1 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t1
private theorem n3723_0_0j2 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t2
private theorem n3723_0_0j3 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t3
private theorem n3723_0_0j5 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t5
private theorem n3723_0_0j6 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3723_0_0v (fun _ => activeSpan126) n3723_0_0t6
private theorem n3723_0_0j7 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t7
private theorem n3723_0_0j8 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t8
private theorem n3723_0_0j9 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3723_0_0v (by simp) n3723_0_0t9
private theorem n3723_0_0j4 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3723_valid endpointValue3724_valid endpointPass3723_4
private theorem n3723_0_0j10 : SpanFeatureComponent (atomOwner ⟨3723,by decide⟩) 126 (⟨132312901,209715200,by decide,by decide⟩ : ℚ) (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3723_valid endpointValue3724_valid endpointPass3723_10
theorem atomReplay3723 : Numerics.SpanFeatureBounds (atomOwner ⟨3723,by decide⟩) (atomSpan ⟨3723,by decide⟩) (atomLeft ⟨3723,by decide⟩) (atomRight ⟨3723,by decide⟩) := by
  have hs : atomSpan ⟨3723,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3723,by decide⟩ = (⟨132312901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3723,by decide⟩ = (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3723_0_0j0
  · exact n3723_0_0j1
  · exact n3723_0_0j2
  · exact n3723_0_0j3
  · exact n3723_0_0j4
  · exact n3723_0_0j5
  · exact n3723_0_0j6
  · exact n3723_0_0j7
  · exact n3723_0_0j8
  · exact n3723_0_0j9
  · exact n3723_0_0j10
private theorem n3724_0_0j0 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t0
private theorem n3724_0_0j1 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t1
private theorem n3724_0_0j2 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t2
private theorem n3724_0_0j3 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t3
private theorem n3724_0_0j5 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t5
private theorem n3724_0_0j6 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3724_0_0v (fun _ => activeSpan126) n3724_0_0t6
private theorem n3724_0_0j7 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t7
private theorem n3724_0_0j8 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t8
private theorem n3724_0_0j9 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3724_0_0v (by simp) n3724_0_0t9
private theorem n3724_0_0j4 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3724_valid endpointValue3725_valid endpointPass3724_4
private theorem n3724_0_0j10 : SpanFeatureComponent (atomOwner ⟨3724,by decide⟩) 126 (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) (⟨446567059,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3724_valid endpointValue3725_valid endpointPass3724_10
theorem atomReplay3724 : Numerics.SpanFeatureBounds (atomOwner ⟨3724,by decide⟩) (atomSpan ⟨3724,by decide⟩) (atomLeft ⟨3724,by decide⟩) (atomRight ⟨3724,by decide⟩) := by
  have hs : atomSpan ⟨3724,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3724,by decide⟩ = (⟨28579938677,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3724,by decide⟩ = (⟨446567059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3724_0_0j0
  · exact n3724_0_0j1
  · exact n3724_0_0j2
  · exact n3724_0_0j3
  · exact n3724_0_0j4
  · exact n3724_0_0j5
  · exact n3724_0_0j6
  · exact n3724_0_0j7
  · exact n3724_0_0j8
  · exact n3724_0_0j9
  · exact n3724_0_0j10
private theorem n3725_0_0j0 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t0
private theorem n3725_0_0j1 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t1
private theorem n3725_0_0j2 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t2
private theorem n3725_0_0j3 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t3
private theorem n3725_0_0j5 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t5
private theorem n3725_0_0j6 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3725_0_0v (fun _ => activeSpan126) n3725_0_0t6
private theorem n3725_0_0j7 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t7
private theorem n3725_0_0j8 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t8
private theorem n3725_0_0j9 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3725_0_0v (by simp) n3725_0_0t9
private theorem n3725_0_0j4 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3725_valid endpointValue3726_valid endpointPass3725_4
private theorem n3725_0_0j10 : SpanFeatureComponent (atomOwner ⟨3725,by decide⟩) 126 (⟨446567059,707788800,by decide,by decide⟩ : ℚ) (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3725_valid endpointValue3726_valid endpointPass3725_10
theorem atomReplay3725 : Numerics.SpanFeatureBounds (atomOwner ⟨3725,by decide⟩) (atomSpan ⟨3725,by decide⟩) (atomLeft ⟨3725,by decide⟩) (atomRight ⟨3725,by decide⟩) := by
  have hs : atomSpan ⟨3725,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3725,by decide⟩ = (⟨446567059,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3725,by decide⟩ = (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3725_0_0j0
  · exact n3725_0_0j1
  · exact n3725_0_0j2
  · exact n3725_0_0j3
  · exact n3725_0_0j4
  · exact n3725_0_0j5
  · exact n3725_0_0j6
  · exact n3725_0_0j7
  · exact n3725_0_0j8
  · exact n3725_0_0j9
  · exact n3725_0_0j10
private theorem n3726_0_0j0 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t0
private theorem n3726_0_0j1 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t1
private theorem n3726_0_0j2 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t2
private theorem n3726_0_0j3 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t3
private theorem n3726_0_0j5 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t5
private theorem n3726_0_0j6 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3726_0_0v (fun _ => activeSpan126) n3726_0_0t6
private theorem n3726_0_0j7 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t7
private theorem n3726_0_0j8 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t8
private theorem n3726_0_0j9 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3726_0_0v (by simp) n3726_0_0t9
private theorem n3726_0_0j4 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3726_valid endpointValue3727_valid endpointPass3726_4
private theorem n3726_0_0j10 : SpanFeatureComponent (atomOwner ⟨3726,by decide⟩) 126 (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3726_valid endpointValue3727_valid endpointPass3726_10
theorem atomReplay3726 : Numerics.SpanFeatureBounds (atomOwner ⟨3726,by decide⟩) (atomSpan ⟨3726,by decide⟩) (atomLeft ⟨3726,by decide⟩) (atomRight ⟨3726,by decide⟩) := by
  have hs : atomSpan ⟨3726,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3726,by decide⟩ = (⟨1058542441,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3726,by decide⟩ = (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3726_0_0j0
  · exact n3726_0_0j1
  · exact n3726_0_0j2
  · exact n3726_0_0j3
  · exact n3726_0_0j4
  · exact n3726_0_0j5
  · exact n3726_0_0j6
  · exact n3726_0_0j7
  · exact n3726_0_0j8
  · exact n3726_0_0j9
  · exact n3726_0_0j10
private theorem n3727_0_0j0 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t0
private theorem n3727_0_0j1 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t1
private theorem n3727_0_0j2 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t2
private theorem n3727_0_0j3 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t3
private theorem n3727_0_0j5 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t5
private theorem n3727_0_0j6 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3727_0_0v (fun _ => activeSpan126) n3727_0_0t6
private theorem n3727_0_0j7 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t7
private theorem n3727_0_0j8 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t8
private theorem n3727_0_0j9 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3727_0_0v (by simp) n3727_0_0t9
private theorem n3727_0_0j4 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3727_valid endpointValue3728_valid endpointPass3727_4
private theorem n3727_0_0j10 : SpanFeatureComponent (atomOwner ⟨3727,by decide⟩) 126 (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3727_valid endpointValue3728_valid endpointPass3727_10
theorem atomReplay3727 : Numerics.SpanFeatureBounds (atomOwner ⟨3727,by decide⟩) (atomSpan ⟨3727,by decide⟩) (atomLeft ⟨3727,by decide⟩) (atomRight ⟨3727,by decide⟩) := by
  have hs : atomSpan ⟨3727,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3727,by decide⟩ = (⟨3572625133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3727,by decide⟩ = (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3727_0_0j0
  · exact n3727_0_0j1
  · exact n3727_0_0j2
  · exact n3727_0_0j3
  · exact n3727_0_0j4
  · exact n3727_0_0j5
  · exact n3727_0_0j6
  · exact n3727_0_0j7
  · exact n3727_0_0j8
  · exact n3727_0_0j9
  · exact n3727_0_0j10
private theorem n3728_0_0j0 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t0
private theorem n3728_0_0j1 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t1
private theorem n3728_0_0j2 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t2
private theorem n3728_0_0j3 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t3
private theorem n3728_0_0j5 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t5
private theorem n3728_0_0j6 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3728_0_0v (fun _ => activeSpan126) n3728_0_0t6
private theorem n3728_0_0j7 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t7
private theorem n3728_0_0j8 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t8
private theorem n3728_0_0j9 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3728_0_0v (by simp) n3728_0_0t9
private theorem n3728_0_0j4 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3728_valid endpointValue3729_valid endpointPass3728_4
private theorem n3728_0_0j10 : SpanFeatureComponent (atomOwner ⟨3728,by decide⟩) 126 (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) (⟨2067543,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3728_valid endpointValue3729_valid endpointPass3728_10
theorem atomReplay3728 : Numerics.SpanFeatureBounds (atomOwner ⟨3728,by decide⟩) (atomSpan ⟨3728,by decide⟩) (atomLeft ⟨3728,by decide⟩) (atomRight ⟨3728,by decide⟩) := by
  have hs : atomSpan ⟨3728,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3728,by decide⟩ = (⟨28581357241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3728,by decide⟩ = (⟨2067543,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3728_0_0j0
  · exact n3728_0_0j1
  · exact n3728_0_0j2
  · exact n3728_0_0j3
  · exact n3728_0_0j4
  · exact n3728_0_0j5
  · exact n3728_0_0j6
  · exact n3728_0_0j7
  · exact n3728_0_0j8
  · exact n3728_0_0j9
  · exact n3728_0_0j10
private theorem n3729_0_0j0 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t0
private theorem n3729_0_0j1 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t1
private theorem n3729_0_0j2 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t2
private theorem n3729_0_0j3 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t3
private theorem n3729_0_0j5 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t5
private theorem n3729_0_0j6 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3729_0_0v (fun _ => activeSpan126) n3729_0_0t6
private theorem n3729_0_0j7 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t7
private theorem n3729_0_0j8 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t8
private theorem n3729_0_0j9 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3729_0_0v (by simp) n3729_0_0t9
private theorem n3729_0_0j4 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3729_valid endpointValue3730_valid endpointPass3729_4
private theorem n3729_0_0j10 : SpanFeatureComponent (atomOwner ⟨3729,by decide⟩) 126 (⟨2067543,3276800,by decide,by decide⟩ : ℚ) (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3729_valid endpointValue3730_valid endpointPass3729_10
theorem atomReplay3729 : Numerics.SpanFeatureBounds (atomOwner ⟨3729,by decide⟩) (atomSpan ⟨3729,by decide⟩) (atomLeft ⟨3729,by decide⟩) (atomRight ⟨3729,by decide⟩) := by
  have hs : atomSpan ⟨3729,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3729,by decide⟩ = (⟨2067543,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3729,by decide⟩ = (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3729_0_0j0
  · exact n3729_0_0j1
  · exact n3729_0_0j2
  · exact n3729_0_0j3
  · exact n3729_0_0j4
  · exact n3729_0_0j5
  · exact n3729_0_0j6
  · exact n3729_0_0j7
  · exact n3729_0_0j8
  · exact n3729_0_0j9
  · exact n3729_0_0j10
private theorem n3730_0_0j0 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t0
private theorem n3730_0_0j1 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t1
private theorem n3730_0_0j2 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t2
private theorem n3730_0_0j3 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t3
private theorem n3730_0_0j5 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t5
private theorem n3730_0_0j6 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3730_0_0v (fun _ => activeSpan126) n3730_0_0t6
private theorem n3730_0_0j7 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t7
private theorem n3730_0_0j8 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t8
private theorem n3730_0_0j9 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3730_0_0v (by simp) n3730_0_0t9
private theorem n3730_0_0j4 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3730_valid endpointValue3731_valid endpointPass3730_4
private theorem n3730_0_0j10 : SpanFeatureComponent (atomOwner ⟨3730,by decide⟩) 126 (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3730_valid endpointValue3731_valid endpointPass3730_10
theorem atomReplay3730 : Numerics.SpanFeatureBounds (atomOwner ⟨3730,by decide⟩) (atomSpan ⟨3730,by decide⟩) (atomLeft ⟨3730,by decide⟩) (atomRight ⟨3730,by decide⟩) := by
  have hs : atomSpan ⟨3730,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3730,by decide⟩ = (⟨28582072631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3730,by decide⟩ = (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3730_0_0j0
  · exact n3730_0_0j1
  · exact n3730_0_0j2
  · exact n3730_0_0j3
  · exact n3730_0_0j4
  · exact n3730_0_0j5
  · exact n3730_0_0j6
  · exact n3730_0_0j7
  · exact n3730_0_0j8
  · exact n3730_0_0j9
  · exact n3730_0_0j10
private theorem n3731_0_0j0 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t0
private theorem n3731_0_0j1 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t1
private theorem n3731_0_0j2 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t2
private theorem n3731_0_0j3 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t3
private theorem n3731_0_0j5 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t5
private theorem n3731_0_0j6 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3731_0_0v (fun _ => activeSpan126) n3731_0_0t6
private theorem n3731_0_0j7 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t7
private theorem n3731_0_0j8 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t8
private theorem n3731_0_0j9 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3731_0_0v (by simp) n3731_0_0t9
private theorem n3731_0_0j4 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3731_valid endpointValue3732_valid endpointPass3731_4
private theorem n3731_0_0j10 : SpanFeatureComponent (atomOwner ⟨3731,by decide⟩) 126 (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3731_valid endpointValue3732_valid endpointPass3731_10
theorem atomReplay3731 : Numerics.SpanFeatureBounds (atomOwner ⟨3731,by decide⟩) (atomSpan ⟨3731,by decide⟩) (atomLeft ⟨3731,by decide⟩) (atomRight ⟨3731,by decide⟩) := by
  have hs : atomSpan ⟨3731,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3731,by decide⟩ = (⟨3572803979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3731,by decide⟩ = (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3731_0_0j0
  · exact n3731_0_0j1
  · exact n3731_0_0j2
  · exact n3731_0_0j3
  · exact n3731_0_0j4
  · exact n3731_0_0j5
  · exact n3731_0_0j6
  · exact n3731_0_0j7
  · exact n3731_0_0j8
  · exact n3731_0_0j9
  · exact n3731_0_0j10
private theorem n3732_0_0j0 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t0
private theorem n3732_0_0j1 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t1
private theorem n3732_0_0j2 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t2
private theorem n3732_0_0j3 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t3
private theorem n3732_0_0j5 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t5
private theorem n3732_0_0j6 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3732_0_0v (fun _ => activeSpan126) n3732_0_0t6
private theorem n3732_0_0j7 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t7
private theorem n3732_0_0j8 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t8
private theorem n3732_0_0j9 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3732_0_0v (by simp) n3732_0_0t9
private theorem n3732_0_0j4 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3732_valid endpointValue3733_valid endpointPass3732_4
private theorem n3732_0_0j10 : SpanFeatureComponent (atomOwner ⟨3732,by decide⟩) 126 (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) (⟨446611769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3732_valid endpointValue3733_valid endpointPass3732_10
theorem atomReplay3732 : Numerics.SpanFeatureBounds (atomOwner ⟨3732,by decide⟩) (atomSpan ⟨3732,by decide⟩) (atomLeft ⟨3732,by decide⟩) (atomRight ⟨3732,by decide⟩) := by
  have hs : atomSpan ⟨3732,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3732,by decide⟩ = (⟨1058621927,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3732,by decide⟩ = (⟨446611769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3732_0_0j0
  · exact n3732_0_0j1
  · exact n3732_0_0j2
  · exact n3732_0_0j3
  · exact n3732_0_0j4
  · exact n3732_0_0j5
  · exact n3732_0_0j6
  · exact n3732_0_0j7
  · exact n3732_0_0j8
  · exact n3732_0_0j9
  · exact n3732_0_0j10
private theorem n3733_0_0j0 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t0
private theorem n3733_0_0j1 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t1
private theorem n3733_0_0j2 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t2
private theorem n3733_0_0j3 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t3
private theorem n3733_0_0j5 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t5
private theorem n3733_0_0j6 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3733_0_0v (fun _ => activeSpan126) n3733_0_0t6
private theorem n3733_0_0j7 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t7
private theorem n3733_0_0j8 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t8
private theorem n3733_0_0j9 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3733_0_0v (by simp) n3733_0_0t9
private theorem n3733_0_0j4 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3733_valid endpointValue3734_valid endpointPass3733_4
private theorem n3733_0_0j10 : SpanFeatureComponent (atomOwner ⟨3733,by decide⟩) 126 (⟨446611769,707788800,by decide,by decide⟩ : ℚ) (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3733_valid endpointValue3734_valid endpointPass3733_10
theorem atomReplay3733 : Numerics.SpanFeatureBounds (atomOwner ⟨3733,by decide⟩) (atomSpan ⟨3733,by decide⟩) (atomLeft ⟨3733,by decide⟩) (atomRight ⟨3733,by decide⟩) := by
  have hs : atomSpan ⟨3733,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3733,by decide⟩ = (⟨446611769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3733,by decide⟩ = (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3733_0_0j0
  · exact n3733_0_0j1
  · exact n3733_0_0j2
  · exact n3733_0_0j3
  · exact n3733_0_0j4
  · exact n3733_0_0j5
  · exact n3733_0_0j6
  · exact n3733_0_0j7
  · exact n3733_0_0j8
  · exact n3733_0_0j9
  · exact n3733_0_0j10
private theorem n3734_0_0j0 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t0
private theorem n3734_0_0j1 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t1
private theorem n3734_0_0j2 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t2
private theorem n3734_0_0j3 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t3
private theorem n3734_0_0j5 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t5
private theorem n3734_0_0j6 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3734_0_0v (fun _ => activeSpan126) n3734_0_0t6
private theorem n3734_0_0j7 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t7
private theorem n3734_0_0j8 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t8
private theorem n3734_0_0j9 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3734_0_0v (by simp) n3734_0_0t9
private theorem n3734_0_0j4 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3734_valid endpointValue3735_valid endpointPass3734_4
private theorem n3734_0_0j10 : SpanFeatureComponent (atomOwner ⟨3734,by decide⟩) 126 (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) (⟨132332771,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3734_valid endpointValue3735_valid endpointPass3734_10
theorem atomReplay3734 : Numerics.SpanFeatureBounds (atomOwner ⟨3734,by decide⟩) (atomSpan ⟨3734,by decide⟩) (atomLeft ⟨3734,by decide⟩) (atomRight ⟨3734,by decide⟩) := by
  have hs : atomSpan ⟨3734,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3734,by decide⟩ = (⟨28583515387,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3734,by decide⟩ = (⟨132332771,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3734_0_0j0
  · exact n3734_0_0j1
  · exact n3734_0_0j2
  · exact n3734_0_0j3
  · exact n3734_0_0j4
  · exact n3734_0_0j5
  · exact n3734_0_0j6
  · exact n3734_0_0j7
  · exact n3734_0_0j8
  · exact n3734_0_0j9
  · exact n3734_0_0j10
private theorem n3735_0_0j0 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t0
private theorem n3735_0_0j1 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t1
private theorem n3735_0_0j2 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t2
private theorem n3735_0_0j3 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t3
private theorem n3735_0_0j5 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t5
private theorem n3735_0_0j6 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3735_0_0v (fun _ => activeSpan126) n3735_0_0t6
private theorem n3735_0_0j7 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t7
private theorem n3735_0_0j8 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t8
private theorem n3735_0_0j9 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3735_0_0v (by simp) n3735_0_0t9
private theorem n3735_0_0j4 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3735_valid endpointValue3736_valid endpointPass3735_4
private theorem n3735_0_0j10 : SpanFeatureComponent (atomOwner ⟨3735,by decide⟩) 126 (⟨132332771,209715200,by decide,by decide⟩ : ℚ) (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3735_valid endpointValue3736_valid endpointPass3735_10
theorem atomReplay3735 : Numerics.SpanFeatureBounds (atomOwner ⟨3735,by decide⟩) (atomSpan ⟨3735,by decide⟩) (atomLeft ⟨3735,by decide⟩) (atomRight ⟨3735,by decide⟩) := by
  have hs : atomSpan ⟨3735,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3735,by decide⟩ = (⟨132332771,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3735,by decide⟩ = (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3735_0_0j0
  · exact n3735_0_0j1
  · exact n3735_0_0j2
  · exact n3735_0_0j3
  · exact n3735_0_0j4
  · exact n3735_0_0j5
  · exact n3735_0_0j6
  · exact n3735_0_0j7
  · exact n3735_0_0j8
  · exact n3735_0_0j9
  · exact n3735_0_0j10
private theorem n3736_0_0j0 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t0
private theorem n3736_0_0j1 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t1
private theorem n3736_0_0j2 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t2
private theorem n3736_0_0j3 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t3
private theorem n3736_0_0j5 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t5
private theorem n3736_0_0j6 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3736_0_0v (fun _ => activeSpan126) n3736_0_0t6
private theorem n3736_0_0j7 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t7
private theorem n3736_0_0j8 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t8
private theorem n3736_0_0j9 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3736_0_0v (by simp) n3736_0_0t9
private theorem n3736_0_0j4 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3736_valid endpointValue3737_valid endpointPass3736_4
private theorem n3736_0_0j10 : SpanFeatureComponent (atomOwner ⟨3736,by decide⟩) 126 (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) (⟨872333,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3736_valid endpointValue3737_valid endpointPass3736_10
theorem atomReplay3736 : Numerics.SpanFeatureBounds (atomOwner ⟨3736,by decide⟩) (atomSpan ⟨3736,by decide⟩) (atomLeft ⟨3736,by decide⟩) (atomRight ⟨3736,by decide⟩) := by
  have hs : atomSpan ⟨3736,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3736,by decide⟩ = (⟨28584242657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3736,by decide⟩ = (⟨872333,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3736_0_0j0
  · exact n3736_0_0j1
  · exact n3736_0_0j2
  · exact n3736_0_0j3
  · exact n3736_0_0j4
  · exact n3736_0_0j5
  · exact n3736_0_0j6
  · exact n3736_0_0j7
  · exact n3736_0_0j8
  · exact n3736_0_0j9
  · exact n3736_0_0j10
private theorem n3737_0_0j0 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t0
private theorem n3737_0_0j1 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t1
private theorem n3737_0_0j2 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t2
private theorem n3737_0_0j3 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t3
private theorem n3737_0_0j5 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t5
private theorem n3737_0_0j6 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3737_0_0v (fun _ => activeSpan126) n3737_0_0t6
private theorem n3737_0_0j7 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t7
private theorem n3737_0_0j8 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t8
private theorem n3737_0_0j9 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3737_0_0v (by simp) n3737_0_0t9
private theorem n3737_0_0j4 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3737_valid endpointValue3738_valid endpointPass3737_4
private theorem n3737_0_0j10 : SpanFeatureComponent (atomOwner ⟨3737,by decide⟩) 126 (⟨872333,1382400,by decide,by decide⟩ : ℚ) (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3737_valid endpointValue3738_valid endpointPass3737_10
theorem atomReplay3737 : Numerics.SpanFeatureBounds (atomOwner ⟨3737,by decide⟩) (atomSpan ⟨3737,by decide⟩) (atomLeft ⟨3737,by decide⟩) (atomRight ⟨3737,by decide⟩) := by
  have hs : atomSpan ⟨3737,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3737,by decide⟩ = (⟨872333,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3737,by decide⟩ = (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3737_0_0j0
  · exact n3737_0_0j1
  · exact n3737_0_0j2
  · exact n3737_0_0j3
  · exact n3737_0_0j4
  · exact n3737_0_0j5
  · exact n3737_0_0j6
  · exact n3737_0_0j7
  · exact n3737_0_0j8
  · exact n3737_0_0j9
  · exact n3737_0_0j10
private theorem n3738_0_0j0 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t0
private theorem n3738_0_0j1 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t1
private theorem n3738_0_0j2 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t2
private theorem n3738_0_0j3 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t3
private theorem n3738_0_0j5 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t5
private theorem n3738_0_0j6 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3738_0_0v (fun _ => activeSpan126) n3738_0_0t6
private theorem n3738_0_0j7 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t7
private theorem n3738_0_0j8 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t8
private theorem n3738_0_0j9 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3738_0_0v (by simp) n3738_0_0t9
private theorem n3738_0_0j4 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3738_valid endpointValue3739_valid endpointPass3738_4
private theorem n3738_0_0j10 : SpanFeatureComponent (atomOwner ⟨3738,by decide⟩) 126 (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3738_valid endpointValue3739_valid endpointPass3738_10
theorem atomReplay3738 : Numerics.SpanFeatureBounds (atomOwner ⟨3738,by decide⟩) (atomSpan ⟨3738,by decide⟩) (atomLeft ⟨3738,by decide⟩) (atomRight ⟨3738,by decide⟩) := by
  have hs : atomSpan ⟨3738,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3738,by decide⟩ = (⟨1058702733,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3738,by decide⟩ = (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3738_0_0j0
  · exact n3738_0_0j1
  · exact n3738_0_0j2
  · exact n3738_0_0j3
  · exact n3738_0_0j4
  · exact n3738_0_0j5
  · exact n3738_0_0j6
  · exact n3738_0_0j7
  · exact n3738_0_0j8
  · exact n3738_0_0j9
  · exact n3738_0_0j10
private theorem n3739_0_0j0 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t0
private theorem n3739_0_0j1 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t1
private theorem n3739_0_0j2 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t2
private theorem n3739_0_0j3 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t3
private theorem n3739_0_0j5 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t5
private theorem n3739_0_0j6 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3739_0_0v (fun _ => activeSpan126) n3739_0_0t6
private theorem n3739_0_0j7 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t7
private theorem n3739_0_0j8 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t8
private theorem n3739_0_0j9 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3739_0_0v (by simp) n3739_0_0t9
private theorem n3739_0_0j4 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3739_valid endpointValue3740_valid endpointPass3739_4
private theorem n3739_0_0j10 : SpanFeatureComponent (atomOwner ⟨3739,by decide⟩) 126 (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3739_valid endpointValue3740_valid endpointPass3739_10
theorem atomReplay3739 : Numerics.SpanFeatureBounds (atomOwner ⟨3739,by decide⟩) (atomSpan ⟨3739,by decide⟩) (atomLeft ⟨3739,by decide⟩) (atomRight ⟨3739,by decide⟩) := by
  have hs : atomSpan ⟨3739,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3739,by decide⟩ = (⟨3573167599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3739,by decide⟩ = (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3739_0_0j0
  · exact n3739_0_0j1
  · exact n3739_0_0j2
  · exact n3739_0_0j3
  · exact n3739_0_0j4
  · exact n3739_0_0j5
  · exact n3739_0_0j6
  · exact n3739_0_0j7
  · exact n3739_0_0j8
  · exact n3739_0_0j9
  · exact n3739_0_0j10
private theorem n3740_0_0j0 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t0
private theorem n3740_0_0j1 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t1
private theorem n3740_0_0j2 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t2
private theorem n3740_0_0j3 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t3
private theorem n3740_0_0j5 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t5
private theorem n3740_0_0j6 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3740_0_0v (fun _ => activeSpan126) n3740_0_0t6
private theorem n3740_0_0j7 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t7
private theorem n3740_0_0j8 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t8
private theorem n3740_0_0j9 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3740_0_0v (by simp) n3740_0_0t9
private theorem n3740_0_0j4 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3740_valid endpointValue3741_valid endpointPass3740_4
private theorem n3740_0_0j10 : SpanFeatureComponent (atomOwner ⟨3740,by decide⟩) 126 (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) (⟨16542869,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3740_valid endpointValue3741_valid endpointPass3740_10
theorem atomReplay3740 : Numerics.SpanFeatureBounds (atomOwner ⟨3740,by decide⟩) (atomSpan ⟨3740,by decide⟩) (atomLeft ⟨3740,by decide⟩) (atomRight ⟨3740,by decide⟩) := by
  have hs : atomSpan ⟨3740,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3740,by decide⟩ = (⟨28585708741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3740,by decide⟩ = (⟨16542869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3740_0_0j0
  · exact n3740_0_0j1
  · exact n3740_0_0j2
  · exact n3740_0_0j3
  · exact n3740_0_0j4
  · exact n3740_0_0j5
  · exact n3740_0_0j6
  · exact n3740_0_0j7
  · exact n3740_0_0j8
  · exact n3740_0_0j9
  · exact n3740_0_0j10
private theorem n3741_0_0j0 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t0
private theorem n3741_0_0j1 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t1
private theorem n3741_0_0j2 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t2
private theorem n3741_0_0j3 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t3
private theorem n3741_0_0j5 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t5
private theorem n3741_0_0j6 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3741_0_0v (fun _ => activeSpan126) n3741_0_0t6
private theorem n3741_0_0j7 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t7
private theorem n3741_0_0j8 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t8
private theorem n3741_0_0j9 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3741_0_0v (by simp) n3741_0_0t9
private theorem n3741_0_0j4 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3741_valid endpointValue3742_valid endpointPass3741_4
private theorem n3741_0_0j10 : SpanFeatureComponent (atomOwner ⟨3741,by decide⟩) 126 (⟨16542869,26214400,by decide,by decide⟩ : ℚ) (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3741_valid endpointValue3742_valid endpointPass3741_10
theorem atomReplay3741 : Numerics.SpanFeatureBounds (atomOwner ⟨3741,by decide⟩) (atomSpan ⟨3741,by decide⟩) (atomLeft ⟨3741,by decide⟩) (atomRight ⟨3741,by decide⟩) := by
  have hs : atomSpan ⟨3741,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3741,by decide⟩ = (⟨16542869,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3741,by decide⟩ = (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3741_0_0j0
  · exact n3741_0_0j1
  · exact n3741_0_0j2
  · exact n3741_0_0j3
  · exact n3741_0_0j4
  · exact n3741_0_0j5
  · exact n3741_0_0j6
  · exact n3741_0_0j7
  · exact n3741_0_0j8
  · exact n3741_0_0j9
  · exact n3741_0_0j10
private theorem n3742_0_0j0 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t0
private theorem n3742_0_0j1 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t1
private theorem n3742_0_0j2 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t2
private theorem n3742_0_0j3 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t3
private theorem n3742_0_0j5 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t5
private theorem n3742_0_0j6 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3742_0_0v (fun _ => activeSpan126) n3742_0_0t6
private theorem n3742_0_0j7 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t7
private theorem n3742_0_0j8 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t8
private theorem n3742_0_0j9 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3742_0_0v (by simp) n3742_0_0t9
private theorem n3742_0_0j4 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3742_valid endpointValue3743_valid endpointPass3742_4
private theorem n3742_0_0j10 : SpanFeatureComponent (atomOwner ⟨3742,by decide⟩) 126 (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3742_valid endpointValue3743_valid endpointPass3742_10
theorem atomReplay3742 : Numerics.SpanFeatureBounds (atomOwner ⟨3742,by decide⟩) (atomSpan ⟨3742,by decide⟩) (atomLeft ⟨3742,by decide⟩) (atomRight ⟨3742,by decide⟩) := by
  have hs : atomSpan ⟨3742,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3742,by decide⟩ = (⟨28586447459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3742,by decide⟩ = (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3742_0_0j0
  · exact n3742_0_0j1
  · exact n3742_0_0j2
  · exact n3742_0_0j3
  · exact n3742_0_0j4
  · exact n3742_0_0j5
  · exact n3742_0_0j6
  · exact n3742_0_0j7
  · exact n3742_0_0j8
  · exact n3742_0_0j9
  · exact n3742_0_0j10
private theorem n3743_0_0j0 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t0
private theorem n3743_0_0j1 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t1
private theorem n3743_0_0j2 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t2
private theorem n3743_0_0j3 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t3
private theorem n3743_0_0j5 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t5
private theorem n3743_0_0j6 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3743_0_0v (fun _ => activeSpan126) n3743_0_0t6
private theorem n3743_0_0j7 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t7
private theorem n3743_0_0j8 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t8
private theorem n3743_0_0j9 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3743_0_0v (by simp) n3743_0_0t9
private theorem n3743_0_0j4 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3743_valid endpointValue3744_valid endpointPass3743_4
private theorem n3743_0_0j10 : SpanFeatureComponent (atomOwner ⟨3743,by decide⟩) 126 (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3743_valid endpointValue3744_valid endpointPass3743_10
theorem atomReplay3743 : Numerics.SpanFeatureBounds (atomOwner ⟨3743,by decide⟩) (atomSpan ⟨3743,by decide⟩) (atomLeft ⟨3743,by decide⟩) (atomRight ⟨3743,by decide⟩) := by
  have hs : atomSpan ⟨3743,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3743,by decide⟩ = (⟨3573352277,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3743,by decide⟩ = (⟨1058784811,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3743_0_0j0
  · exact n3743_0_0j1
  · exact n3743_0_0j2
  · exact n3743_0_0j3
  · exact n3743_0_0j4
  · exact n3743_0_0j5
  · exact n3743_0_0j6
  · exact n3743_0_0j7
  · exact n3743_0_0j8
  · exact n3743_0_0j9
  · exact n3743_0_0j10

theorem replayPart116 : CoversIndices AtomReplayed 3712 3744 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3712 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3712
  · intro h
    exact atomReplay3713
  · intro h
    exact atomReplay3714
  · intro h
    exact atomReplay3715
  · intro h
    exact atomReplay3716
  · intro h
    exact atomReplay3717
  · intro h
    exact atomReplay3718
  · intro h
    exact atomReplay3719
  · intro h
    exact atomReplay3720
  · intro h
    exact atomReplay3721
  · intro h
    exact atomReplay3722
  · intro h
    exact atomReplay3723
  · intro h
    exact atomReplay3724
  · intro h
    exact atomReplay3725
  · intro h
    exact atomReplay3726
  · intro h
    exact atomReplay3727
  · intro h
    exact atomReplay3728
  · intro h
    exact atomReplay3729
  · intro h
    exact atomReplay3730
  · intro h
    exact atomReplay3731
  · intro h
    exact atomReplay3732
  · intro h
    exact atomReplay3733
  · intro h
    exact atomReplay3734
  · intro h
    exact atomReplay3735
  · intro h
    exact atomReplay3736
  · intro h
    exact atomReplay3737
  · intro h
    exact atomReplay3738
  · intro h
    exact atomReplay3739
  · intro h
    exact atomReplay3740
  · intro h
    exact atomReplay3741
  · intro h
    exact atomReplay3742
  · intro h
    exact atomReplay3743
end Frankl.CertificateFeature
