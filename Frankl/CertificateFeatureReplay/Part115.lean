import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part115
import Frankl.CertificateFeatureReplay.Part113
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3680_0_0j0 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t0
private theorem n3680_0_0j1 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t1
private theorem n3680_0_0j2 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t2
private theorem n3680_0_0j3 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t3
private theorem n3680_0_0j5 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t5
private theorem n3680_0_0j6 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3680_0_0v (fun _ => activeSpan126) n3680_0_0t6
private theorem n3680_0_0j7 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t7
private theorem n3680_0_0j8 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t8
private theorem n3680_0_0j9 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3680_0_0v (by simp) n3680_0_0t9
private theorem n3680_0_0j4 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3680_valid endpointValue3681_valid endpointPass3680_4
private theorem n3680_0_0j10 : SpanFeatureComponent (atomOwner ⟨3680,by decide⟩) 126 (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) (⟨2066393,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3680_valid endpointValue3681_valid endpointPass3680_10
theorem atomReplay3680 : Numerics.SpanFeatureBounds (atomOwner ⟨3680,by decide⟩) (atomSpan ⟨3680,by decide⟩) (atomLeft ⟨3680,by decide⟩) (atomRight ⟨3680,by decide⟩) := by
  have hs : atomSpan ⟨3680,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3680,by decide⟩ = (⟨28565515081,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3680,by decide⟩ = (⟨2066393,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3680_0_0j0
  · exact n3680_0_0j1
  · exact n3680_0_0j2
  · exact n3680_0_0j3
  · exact n3680_0_0j4
  · exact n3680_0_0j5
  · exact n3680_0_0j6
  · exact n3680_0_0j7
  · exact n3680_0_0j8
  · exact n3680_0_0j9
  · exact n3680_0_0j10
private theorem n3681_0_0j0 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t0
private theorem n3681_0_0j1 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t1
private theorem n3681_0_0j2 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t2
private theorem n3681_0_0j3 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t3
private theorem n3681_0_0j5 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t5
private theorem n3681_0_0j6 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3681_0_0v (fun _ => activeSpan126) n3681_0_0t6
private theorem n3681_0_0j7 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t7
private theorem n3681_0_0j8 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t8
private theorem n3681_0_0j9 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3681_0_0v (by simp) n3681_0_0t9
private theorem n3681_0_0j4 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3681_valid endpointValue3682_valid endpointPass3681_4
private theorem n3681_0_0j10 : SpanFeatureComponent (atomOwner ⟨3681,by decide⟩) 126 (⟨2066393,3276800,by decide,by decide⟩ : ℚ) (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3681_valid endpointValue3682_valid endpointPass3681_10
theorem atomReplay3681 : Numerics.SpanFeatureBounds (atomOwner ⟨3681,by decide⟩) (atomSpan ⟨3681,by decide⟩) (atomLeft ⟨3681,by decide⟩) (atomRight ⟨3681,by decide⟩) := by
  have hs : atomSpan ⟨3681,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3681,by decide⟩ = (⟨2066393,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3681,by decide⟩ = (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3681_0_0j0
  · exact n3681_0_0j1
  · exact n3681_0_0j2
  · exact n3681_0_0j3
  · exact n3681_0_0j4
  · exact n3681_0_0j5
  · exact n3681_0_0j6
  · exact n3681_0_0j7
  · exact n3681_0_0j8
  · exact n3681_0_0j9
  · exact n3681_0_0j10
private theorem n3682_0_0j0 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t0
private theorem n3682_0_0j1 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t1
private theorem n3682_0_0j2 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t2
private theorem n3682_0_0j3 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t3
private theorem n3682_0_0j5 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t5
private theorem n3682_0_0j6 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3682_0_0v (fun _ => activeSpan126) n3682_0_0t6
private theorem n3682_0_0j7 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t7
private theorem n3682_0_0j8 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t8
private theorem n3682_0_0j9 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3682_0_0v (by simp) n3682_0_0t9
private theorem n3682_0_0j4 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3682_valid endpointValue3683_valid endpointPass3682_4
private theorem n3682_0_0j10 : SpanFeatureComponent (atomOwner ⟨3682,by decide⟩) 126 (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3682_valid endpointValue3683_valid endpointPass3682_10
theorem atomReplay3682 : Numerics.SpanFeatureBounds (atomOwner ⟨3682,by decide⟩) (atomSpan ⟨3682,by decide⟩) (atomLeft ⟨3682,by decide⟩) (atomRight ⟨3682,by decide⟩) := by
  have hs : atomSpan ⟨3682,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3682,by decide⟩ = (⟨28566119879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3682,by decide⟩ = (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3682_0_0j0
  · exact n3682_0_0j1
  · exact n3682_0_0j2
  · exact n3682_0_0j3
  · exact n3682_0_0j4
  · exact n3682_0_0j5
  · exact n3682_0_0j6
  · exact n3682_0_0j7
  · exact n3682_0_0j8
  · exact n3682_0_0j9
  · exact n3682_0_0j10
private theorem n3683_0_0j0 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t0
private theorem n3683_0_0j1 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t1
private theorem n3683_0_0j2 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t2
private theorem n3683_0_0j3 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t3
private theorem n3683_0_0j5 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t5
private theorem n3683_0_0j6 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3683_0_0v (fun _ => activeSpan126) n3683_0_0t6
private theorem n3683_0_0j7 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t7
private theorem n3683_0_0j8 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t8
private theorem n3683_0_0j9 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3683_0_0v (by simp) n3683_0_0t9
private theorem n3683_0_0j4 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3683_valid endpointValue3684_valid endpointPass3683_4
private theorem n3683_0_0j10 : SpanFeatureComponent (atomOwner ⟨3683,by decide⟩) 126 (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3683_valid endpointValue3684_valid endpointPass3683_10
theorem atomReplay3683 : Numerics.SpanFeatureBounds (atomOwner ⟨3683,by decide⟩) (atomSpan ⟨3683,by decide⟩) (atomLeft ⟨3683,by decide⟩) (atomRight ⟨3683,by decide⟩) := by
  have hs : atomSpan ⟨3683,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3683,by decide⟩ = (⟨3570803027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3683,by decide⟩ = (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3683_0_0j0
  · exact n3683_0_0j1
  · exact n3683_0_0j2
  · exact n3683_0_0j3
  · exact n3683_0_0j4
  · exact n3683_0_0j5
  · exact n3683_0_0j6
  · exact n3683_0_0j7
  · exact n3683_0_0j8
  · exact n3683_0_0j9
  · exact n3683_0_0j10
private theorem n3684_0_0j0 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t0
private theorem n3684_0_0j1 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t1
private theorem n3684_0_0j2 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t2
private theorem n3684_0_0j3 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t3
private theorem n3684_0_0j5 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t5
private theorem n3684_0_0j6 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3684_0_0v (fun _ => activeSpan126) n3684_0_0t6
private theorem n3684_0_0j7 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t7
private theorem n3684_0_0j8 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t8
private theorem n3684_0_0j9 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3684_0_0v (by simp) n3684_0_0t9
private theorem n3684_0_0j4 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3684_valid endpointValue3685_valid endpointPass3684_4
private theorem n3684_0_0j10 : SpanFeatureComponent (atomOwner ⟨3684,by decide⟩) 126 (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) (⟨446359949,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3684_valid endpointValue3685_valid endpointPass3684_10
theorem atomReplay3684 : Numerics.SpanFeatureBounds (atomOwner ⟨3684,by decide⟩) (atomSpan ⟨3684,by decide⟩) (atomLeft ⟨3684,by decide⟩) (atomRight ⟨3684,by decide⟩) := by
  have hs : atomSpan ⟨3684,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3684,by decide⟩ = (⟨1058027031,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3684,by decide⟩ = (⟨446359949,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3684_0_0j0
  · exact n3684_0_0j1
  · exact n3684_0_0j2
  · exact n3684_0_0j3
  · exact n3684_0_0j4
  · exact n3684_0_0j5
  · exact n3684_0_0j6
  · exact n3684_0_0j7
  · exact n3684_0_0j8
  · exact n3684_0_0j9
  · exact n3684_0_0j10
private theorem n3685_0_0j0 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t0
private theorem n3685_0_0j1 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t1
private theorem n3685_0_0j2 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t2
private theorem n3685_0_0j3 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t3
private theorem n3685_0_0j5 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t5
private theorem n3685_0_0j6 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3685_0_0v (fun _ => activeSpan126) n3685_0_0t6
private theorem n3685_0_0j7 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t7
private theorem n3685_0_0j8 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t8
private theorem n3685_0_0j9 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3685_0_0v (by simp) n3685_0_0t9
private theorem n3685_0_0j4 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3685_valid endpointValue3686_valid endpointPass3685_4
private theorem n3685_0_0j10 : SpanFeatureComponent (atomOwner ⟨3685,by decide⟩) 126 (⟨446359949,707788800,by decide,by decide⟩ : ℚ) (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3685_valid endpointValue3686_valid endpointPass3685_10
theorem atomReplay3685 : Numerics.SpanFeatureBounds (atomOwner ⟨3685,by decide⟩) (atomSpan ⟨3685,by decide⟩) (atomLeft ⟨3685,by decide⟩) (atomRight ⟨3685,by decide⟩) := by
  have hs : atomSpan ⟨3685,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3685,by decide⟩ = (⟨446359949,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3685,by decide⟩ = (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3685_0_0j0
  · exact n3685_0_0j1
  · exact n3685_0_0j2
  · exact n3685_0_0j3
  · exact n3685_0_0j4
  · exact n3685_0_0j5
  · exact n3685_0_0j6
  · exact n3685_0_0j7
  · exact n3685_0_0j8
  · exact n3685_0_0j9
  · exact n3685_0_0j10
private theorem n3686_0_0j0 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t0
private theorem n3686_0_0j1 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t1
private theorem n3686_0_0j2 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t2
private theorem n3686_0_0j3 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t3
private theorem n3686_0_0j5 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t5
private theorem n3686_0_0j6 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3686_0_0v (fun _ => activeSpan126) n3686_0_0t6
private theorem n3686_0_0j7 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t7
private theorem n3686_0_0j8 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t8
private theorem n3686_0_0j9 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3686_0_0v (by simp) n3686_0_0t9
private theorem n3686_0_0j4 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3686_valid endpointValue3687_valid endpointPass3686_4
private theorem n3686_0_0j10 : SpanFeatureComponent (atomOwner ⟨3686,by decide⟩) 126 (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) (⟨132257659,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3686_valid endpointValue3687_valid endpointPass3686_10
theorem atomReplay3686 : Numerics.SpanFeatureBounds (atomOwner ⟨3686,by decide⟩) (atomSpan ⟨3686,by decide⟩) (atomLeft ⟨3686,by decide⟩) (atomRight ⟨3686,by decide⟩) := by
  have hs : atomSpan ⟨3686,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3686,by decide⟩ = (⟨28567344907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3686,by decide⟩ = (⟨132257659,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3686_0_0j0
  · exact n3686_0_0j1
  · exact n3686_0_0j2
  · exact n3686_0_0j3
  · exact n3686_0_0j4
  · exact n3686_0_0j5
  · exact n3686_0_0j6
  · exact n3686_0_0j7
  · exact n3686_0_0j8
  · exact n3686_0_0j9
  · exact n3686_0_0j10
private theorem n3687_0_0j0 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t0
private theorem n3687_0_0j1 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t1
private theorem n3687_0_0j2 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t2
private theorem n3687_0_0j3 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t3
private theorem n3687_0_0j5 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t5
private theorem n3687_0_0j6 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3687_0_0v (fun _ => activeSpan126) n3687_0_0t6
private theorem n3687_0_0j7 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t7
private theorem n3687_0_0j8 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t8
private theorem n3687_0_0j9 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3687_0_0v (by simp) n3687_0_0t9
private theorem n3687_0_0j4 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3687_valid endpointValue3688_valid endpointPass3687_4
private theorem n3687_0_0j10 : SpanFeatureComponent (atomOwner ⟨3687,by decide⟩) 126 (⟨132257659,209715200,by decide,by decide⟩ : ℚ) (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3687_valid endpointValue3688_valid endpointPass3687_10
theorem atomReplay3687 : Numerics.SpanFeatureBounds (atomOwner ⟨3687,by decide⟩) (atomSpan ⟨3687,by decide⟩) (atomLeft ⟨3687,by decide⟩) (atomRight ⟨3687,by decide⟩) := by
  have hs : atomSpan ⟨3687,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3687,by decide⟩ = (⟨132257659,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3687,by decide⟩ = (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3687_0_0j0
  · exact n3687_0_0j1
  · exact n3687_0_0j2
  · exact n3687_0_0j3
  · exact n3687_0_0j4
  · exact n3687_0_0j5
  · exact n3687_0_0j6
  · exact n3687_0_0j7
  · exact n3687_0_0j8
  · exact n3687_0_0j9
  · exact n3687_0_0j10
private theorem n3688_0_0j0 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t0
private theorem n3688_0_0j1 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t1
private theorem n3688_0_0j2 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t2
private theorem n3688_0_0j3 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t3
private theorem n3688_0_0j5 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t5
private theorem n3688_0_0j6 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3688_0_0v (fun _ => activeSpan126) n3688_0_0t6
private theorem n3688_0_0j7 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t7
private theorem n3688_0_0j8 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t8
private theorem n3688_0_0j9 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3688_0_0v (by simp) n3688_0_0t9
private theorem n3688_0_0j4 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3688_valid endpointValue3689_valid endpointPass3688_4
private theorem n3688_0_0j10 : SpanFeatureComponent (atomOwner ⟨3688,by decide⟩) 126 (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) (⟨6974677,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3688_valid endpointValue3689_valid endpointPass3688_10
theorem atomReplay3688 : Numerics.SpanFeatureBounds (atomOwner ⟨3688,by decide⟩) (atomSpan ⟨3688,by decide⟩) (atomLeft ⟨3688,by decide⟩) (atomRight ⟨3688,by decide⟩) := by
  have hs : atomSpan ⟨3688,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3688,by decide⟩ = (⟨28567965041,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3688,by decide⟩ = (⟨6974677,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3688_0_0j0
  · exact n3688_0_0j1
  · exact n3688_0_0j2
  · exact n3688_0_0j3
  · exact n3688_0_0j4
  · exact n3688_0_0j5
  · exact n3688_0_0j6
  · exact n3688_0_0j7
  · exact n3688_0_0j8
  · exact n3688_0_0j9
  · exact n3688_0_0j10
private theorem n3689_0_0j0 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t0
private theorem n3689_0_0j1 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t1
private theorem n3689_0_0j2 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t2
private theorem n3689_0_0j3 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t3
private theorem n3689_0_0j5 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t5
private theorem n3689_0_0j6 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3689_0_0v (fun _ => activeSpan126) n3689_0_0t6
private theorem n3689_0_0j7 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t7
private theorem n3689_0_0j8 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t8
private theorem n3689_0_0j9 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3689_0_0v (by simp) n3689_0_0t9
private theorem n3689_0_0j4 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3689_valid endpointValue3690_valid endpointPass3689_4
private theorem n3689_0_0j10 : SpanFeatureComponent (atomOwner ⟨3689,by decide⟩) 126 (⟨6974677,11059200,by decide,by decide⟩ : ℚ) (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3689_valid endpointValue3690_valid endpointPass3689_10
theorem atomReplay3689 : Numerics.SpanFeatureBounds (atomOwner ⟨3689,by decide⟩) (atomSpan ⟨3689,by decide⟩) (atomLeft ⟨3689,by decide⟩) (atomRight ⟨3689,by decide⟩) := by
  have hs : atomSpan ⟨3689,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3689,by decide⟩ = (⟨6974677,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3689,by decide⟩ = (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3689_0_0j0
  · exact n3689_0_0j1
  · exact n3689_0_0j2
  · exact n3689_0_0j3
  · exact n3689_0_0j4
  · exact n3689_0_0j5
  · exact n3689_0_0j6
  · exact n3689_0_0j7
  · exact n3689_0_0j8
  · exact n3689_0_0j9
  · exact n3689_0_0j10
private theorem n3690_0_0j0 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t0
private theorem n3690_0_0j1 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t1
private theorem n3690_0_0j2 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t2
private theorem n3690_0_0j3 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t3
private theorem n3690_0_0j5 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t5
private theorem n3690_0_0j6 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3690_0_0v (fun _ => activeSpan126) n3690_0_0t6
private theorem n3690_0_0j7 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t7
private theorem n3690_0_0j8 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t8
private theorem n3690_0_0j9 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3690_0_0v (by simp) n3690_0_0t9
private theorem n3690_0_0j4 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3690_valid endpointValue3691_valid endpointPass3690_4
private theorem n3690_0_0j10 : SpanFeatureComponent (atomOwner ⟨3690,by decide⟩) 126 (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3690_valid endpointValue3691_valid endpointPass3690_10
theorem atomReplay3690 : Numerics.SpanFeatureBounds (atomOwner ⟨3690,by decide⟩) (atomSpan ⟨3690,by decide⟩) (atomLeft ⟨3690,by decide⟩) (atomRight ⟨3690,by decide⟩) := by
  have hs : atomSpan ⟨3690,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3690,by decide⟩ = (⟨1058095933,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3690,by decide⟩ = (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3690_0_0j0
  · exact n3690_0_0j1
  · exact n3690_0_0j2
  · exact n3690_0_0j3
  · exact n3690_0_0j4
  · exact n3690_0_0j5
  · exact n3690_0_0j6
  · exact n3690_0_0j7
  · exact n3690_0_0j8
  · exact n3690_0_0j9
  · exact n3690_0_0j10
private theorem n3691_0_0j0 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t0
private theorem n3691_0_0j1 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t1
private theorem n3691_0_0j2 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t2
private theorem n3691_0_0j3 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t3
private theorem n3691_0_0j5 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t5
private theorem n3691_0_0j6 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3691_0_0v (fun _ => activeSpan126) n3691_0_0t6
private theorem n3691_0_0j7 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t7
private theorem n3691_0_0j8 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t8
private theorem n3691_0_0j9 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3691_0_0v (by simp) n3691_0_0t9
private theorem n3691_0_0j4 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3691_valid endpointValue3692_valid endpointPass3691_4
private theorem n3691_0_0j10 : SpanFeatureComponent (atomOwner ⟨3691,by decide⟩) 126 (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3691_valid endpointValue3692_valid endpointPass3691_10
theorem atomReplay3691 : Numerics.SpanFeatureBounds (atomOwner ⟨3691,by decide⟩) (atomSpan ⟨3691,by decide⟩) (atomLeft ⟨3691,by decide⟩) (atomRight ⟨3691,by decide⟩) := by
  have hs : atomSpan ⟨3691,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3691,by decide⟩ = (⟨3571113079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3691,by decide⟩ = (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3691_0_0j0
  · exact n3691_0_0j1
  · exact n3691_0_0j2
  · exact n3691_0_0j3
  · exact n3691_0_0j4
  · exact n3691_0_0j5
  · exact n3691_0_0j6
  · exact n3691_0_0j7
  · exact n3691_0_0j8
  · exact n3691_0_0j9
  · exact n3691_0_0j10
private theorem n3692_0_0j0 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t0
private theorem n3692_0_0j1 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t1
private theorem n3692_0_0j2 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t2
private theorem n3692_0_0j3 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t3
private theorem n3692_0_0j5 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t5
private theorem n3692_0_0j6 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3692_0_0v (fun _ => activeSpan126) n3692_0_0t6
private theorem n3692_0_0j7 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t7
private theorem n3692_0_0j8 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t8
private theorem n3692_0_0j9 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3692_0_0v (by simp) n3692_0_0t9
private theorem n3692_0_0j4 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3692_valid endpointValue3693_valid endpointPass3692_4
private theorem n3692_0_0j10 : SpanFeatureComponent (atomOwner ⟨3692,by decide⟩) 126 (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) (⟨16533297,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3692_valid endpointValue3693_valid endpointPass3692_10
theorem atomReplay3692 : Numerics.SpanFeatureBounds (atomOwner ⟨3692,by decide⟩) (atomSpan ⟨3692,by decide⟩) (atomLeft ⟨3692,by decide⟩) (atomRight ⟨3692,by decide⟩) := by
  have hs : atomSpan ⟨3692,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3692,by decide⟩ = (⟨28569220309,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3692,by decide⟩ = (⟨16533297,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3692_0_0j0
  · exact n3692_0_0j1
  · exact n3692_0_0j2
  · exact n3692_0_0j3
  · exact n3692_0_0j4
  · exact n3692_0_0j5
  · exact n3692_0_0j6
  · exact n3692_0_0j7
  · exact n3692_0_0j8
  · exact n3692_0_0j9
  · exact n3692_0_0j10
private theorem n3693_0_0j0 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t0
private theorem n3693_0_0j1 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t1
private theorem n3693_0_0j2 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t2
private theorem n3693_0_0j3 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t3
private theorem n3693_0_0j5 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t5
private theorem n3693_0_0j6 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3693_0_0v (fun _ => activeSpan126) n3693_0_0t6
private theorem n3693_0_0j7 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t7
private theorem n3693_0_0j8 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t8
private theorem n3693_0_0j9 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3693_0_0v (by simp) n3693_0_0t9
private theorem n3693_0_0j4 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3693_valid endpointValue3694_valid endpointPass3693_4
private theorem n3693_0_0j10 : SpanFeatureComponent (atomOwner ⟨3693,by decide⟩) 126 (⟨16533297,26214400,by decide,by decide⟩ : ℚ) (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3693_valid endpointValue3694_valid endpointPass3693_10
theorem atomReplay3693 : Numerics.SpanFeatureBounds (atomOwner ⟨3693,by decide⟩) (atomSpan ⟨3693,by decide⟩) (atomLeft ⟨3693,by decide⟩) (atomRight ⟨3693,by decide⟩) := by
  have hs : atomSpan ⟨3693,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3693,by decide⟩ = (⟨16533297,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3693,by decide⟩ = (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3693_0_0j0
  · exact n3693_0_0j1
  · exact n3693_0_0j2
  · exact n3693_0_0j3
  · exact n3693_0_0j4
  · exact n3693_0_0j5
  · exact n3693_0_0j6
  · exact n3693_0_0j7
  · exact n3693_0_0j8
  · exact n3693_0_0j9
  · exact n3693_0_0j10
private theorem n3694_0_0j0 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t0
private theorem n3694_0_0j1 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t1
private theorem n3694_0_0j2 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t2
private theorem n3694_0_0j3 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t3
private theorem n3694_0_0j5 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t5
private theorem n3694_0_0j6 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3694_0_0v (fun _ => activeSpan126) n3694_0_0t6
private theorem n3694_0_0j7 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t7
private theorem n3694_0_0j8 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t8
private theorem n3694_0_0j9 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3694_0_0v (by simp) n3694_0_0t9
private theorem n3694_0_0j4 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3694_valid endpointValue3695_valid endpointPass3694_4
private theorem n3694_0_0j10 : SpanFeatureComponent (atomOwner ⟨3694,by decide⟩) 126 (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3694_valid endpointValue3695_valid endpointPass3694_10
theorem atomReplay3694 : Numerics.SpanFeatureBounds (atomOwner ⟨3694,by decide⟩) (atomSpan ⟨3694,by decide⟩) (atomLeft ⟨3694,by decide⟩) (atomRight ⟨3694,by decide⟩) := by
  have hs : atomSpan ⟨3694,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3694,by decide⟩ = (⟨28569855347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3694,by decide⟩ = (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3694_0_0j0
  · exact n3694_0_0j1
  · exact n3694_0_0j2
  · exact n3694_0_0j3
  · exact n3694_0_0j4
  · exact n3694_0_0j5
  · exact n3694_0_0j6
  · exact n3694_0_0j7
  · exact n3694_0_0j8
  · exact n3694_0_0j9
  · exact n3694_0_0j10
private theorem n3695_0_0j0 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t0
private theorem n3695_0_0j1 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t1
private theorem n3695_0_0j2 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t2
private theorem n3695_0_0j3 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t3
private theorem n3695_0_0j5 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t5
private theorem n3695_0_0j6 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3695_0_0v (fun _ => activeSpan126) n3695_0_0t6
private theorem n3695_0_0j7 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t7
private theorem n3695_0_0j8 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t8
private theorem n3695_0_0j9 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3695_0_0v (by simp) n3695_0_0t9
private theorem n3695_0_0j4 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3695_valid endpointValue3696_valid endpointPass3695_4
private theorem n3695_0_0j10 : SpanFeatureComponent (atomOwner ⟨3695,by decide⟩) 126 (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3695_valid endpointValue3696_valid endpointPass3695_10
theorem atomReplay3695 : Numerics.SpanFeatureBounds (atomOwner ⟨3695,by decide⟩) (atomSpan ⟨3695,by decide⟩) (atomLeft ⟨3695,by decide⟩) (atomRight ⟨3695,by decide⟩) := by
  have hs : atomSpan ⟨3695,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3695,by decide⟩ = (⟨3571271837,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3695,by decide⟩ = (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3695_0_0j0
  · exact n3695_0_0j1
  · exact n3695_0_0j2
  · exact n3695_0_0j3
  · exact n3695_0_0j4
  · exact n3695_0_0j5
  · exact n3695_0_0j6
  · exact n3695_0_0j7
  · exact n3695_0_0j8
  · exact n3695_0_0j9
  · exact n3695_0_0j10
private theorem n3696_0_0j0 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t0
private theorem n3696_0_0j1 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t1
private theorem n3696_0_0j2 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t2
private theorem n3696_0_0j3 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t3
private theorem n3696_0_0j5 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t5
private theorem n3696_0_0j6 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3696_0_0v (fun _ => activeSpan126) n3696_0_0t6
private theorem n3696_0_0j7 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t7
private theorem n3696_0_0j8 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t8
private theorem n3696_0_0j9 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3696_0_0v (by simp) n3696_0_0t9
private theorem n3696_0_0j4 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3696_valid endpointValue3697_valid endpointPass3696_4
private theorem n3696_0_0j10 : SpanFeatureComponent (atomOwner ⟨3696,by decide⟩) 126 (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) (⟨55802377,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3696_valid endpointValue3697_valid endpointPass3696_10
theorem atomReplay3696 : Numerics.SpanFeatureBounds (atomOwner ⟨3696,by decide⟩) (atomSpan ⟨3696,by decide⟩) (atomLeft ⟨3696,by decide⟩) (atomRight ⟨3696,by decide⟩) := by
  have hs : atomSpan ⟨3696,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3696,by decide⟩ = (⟨1058166491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3696,by decide⟩ = (⟨55802377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3696_0_0j0
  · exact n3696_0_0j1
  · exact n3696_0_0j2
  · exact n3696_0_0j3
  · exact n3696_0_0j4
  · exact n3696_0_0j5
  · exact n3696_0_0j6
  · exact n3696_0_0j7
  · exact n3696_0_0j8
  · exact n3696_0_0j9
  · exact n3696_0_0j10
private theorem n3697_0_0j0 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t0
private theorem n3697_0_0j1 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t1
private theorem n3697_0_0j2 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t2
private theorem n3697_0_0j3 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t3
private theorem n3697_0_0j5 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t5
private theorem n3697_0_0j6 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3697_0_0v (fun _ => activeSpan126) n3697_0_0t6
private theorem n3697_0_0j7 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t7
private theorem n3697_0_0j8 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t8
private theorem n3697_0_0j9 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3697_0_0v (by simp) n3697_0_0t9
private theorem n3697_0_0j4 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3697_valid endpointValue3698_valid endpointPass3697_4
private theorem n3697_0_0j10 : SpanFeatureComponent (atomOwner ⟨3697,by decide⟩) 126 (⟨55802377,88473600,by decide,by decide⟩ : ℚ) (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3697_valid endpointValue3698_valid endpointPass3697_10
theorem atomReplay3697 : Numerics.SpanFeatureBounds (atomOwner ⟨3697,by decide⟩) (atomSpan ⟨3697,by decide⟩) (atomLeft ⟨3697,by decide⟩) (atomRight ⟨3697,by decide⟩) := by
  have hs : atomSpan ⟨3697,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3697,by decide⟩ = (⟨55802377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3697,by decide⟩ = (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3697_0_0j0
  · exact n3697_0_0j1
  · exact n3697_0_0j2
  · exact n3697_0_0j3
  · exact n3697_0_0j4
  · exact n3697_0_0j5
  · exact n3697_0_0j6
  · exact n3697_0_0j7
  · exact n3697_0_0j8
  · exact n3697_0_0j9
  · exact n3697_0_0j10
private theorem n3698_0_0j0 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t0
private theorem n3698_0_0j1 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t1
private theorem n3698_0_0j2 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t2
private theorem n3698_0_0j3 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t3
private theorem n3698_0_0j5 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t5
private theorem n3698_0_0j6 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3698_0_0v (fun _ => activeSpan126) n3698_0_0t6
private theorem n3698_0_0j7 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t7
private theorem n3698_0_0j8 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t8
private theorem n3698_0_0j9 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3698_0_0v (by simp) n3698_0_0t9
private theorem n3698_0_0j4 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3698_valid endpointValue3699_valid endpointPass3698_4
private theorem n3698_0_0j10 : SpanFeatureComponent (atomOwner ⟨3698,by decide⟩) 126 (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) (⟨132275297,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3698_valid endpointValue3699_valid endpointPass3698_10
theorem atomReplay3698 : Numerics.SpanFeatureBounds (atomOwner ⟨3698,by decide⟩) (atomSpan ⟨3698,by decide⟩) (atomLeft ⟨3698,by decide⟩) (atomRight ⟨3698,by decide⟩) := by
  have hs : atomSpan ⟨3698,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3698,by decide⟩ = (⟨28571139991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3698,by decide⟩ = (⟨132275297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3698_0_0j0
  · exact n3698_0_0j1
  · exact n3698_0_0j2
  · exact n3698_0_0j3
  · exact n3698_0_0j4
  · exact n3698_0_0j5
  · exact n3698_0_0j6
  · exact n3698_0_0j7
  · exact n3698_0_0j8
  · exact n3698_0_0j9
  · exact n3698_0_0j10
private theorem n3699_0_0j0 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t0
private theorem n3699_0_0j1 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t1
private theorem n3699_0_0j2 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t2
private theorem n3699_0_0j3 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t3
private theorem n3699_0_0j5 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t5
private theorem n3699_0_0j6 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3699_0_0v (fun _ => activeSpan126) n3699_0_0t6
private theorem n3699_0_0j7 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t7
private theorem n3699_0_0j8 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t8
private theorem n3699_0_0j9 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3699_0_0v (by simp) n3699_0_0t9
private theorem n3699_0_0j4 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3699_valid endpointValue3700_valid endpointPass3699_4
private theorem n3699_0_0j10 : SpanFeatureComponent (atomOwner ⟨3699,by decide⟩) 126 (⟨132275297,209715200,by decide,by decide⟩ : ℚ) (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3699_valid endpointValue3700_valid endpointPass3699_10
theorem atomReplay3699 : Numerics.SpanFeatureBounds (atomOwner ⟨3699,by decide⟩) (atomSpan ⟨3699,by decide⟩) (atomLeft ⟨3699,by decide⟩) (atomRight ⟨3699,by decide⟩) := by
  have hs : atomSpan ⟨3699,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3699,by decide⟩ = (⟨132275297,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3699,by decide⟩ = (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3699_0_0j0
  · exact n3699_0_0j1
  · exact n3699_0_0j2
  · exact n3699_0_0j3
  · exact n3699_0_0j4
  · exact n3699_0_0j5
  · exact n3699_0_0j6
  · exact n3699_0_0j7
  · exact n3699_0_0j8
  · exact n3699_0_0j9
  · exact n3699_0_0j10
private theorem n3700_0_0j0 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t0
private theorem n3700_0_0j1 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t1
private theorem n3700_0_0j2 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t2
private theorem n3700_0_0j3 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t3
private theorem n3700_0_0j5 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t5
private theorem n3700_0_0j6 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3700_0_0v (fun _ => activeSpan126) n3700_0_0t6
private theorem n3700_0_0j7 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t7
private theorem n3700_0_0j8 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t8
private theorem n3700_0_0j9 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3700_0_0v (by simp) n3700_0_0t9
private theorem n3700_0_0j4 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3700_valid endpointValue3701_valid endpointPass3700_4
private theorem n3700_0_0j10 : SpanFeatureComponent (atomOwner ⟨3700,by decide⟩) 126 (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) (⟨446439313,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3700_valid endpointValue3701_valid endpointPass3700_10
theorem atomReplay3700 : Numerics.SpanFeatureBounds (atomOwner ⟨3700,by decide⟩) (atomSpan ⟨3700,by decide⟩) (atomLeft ⟨3700,by decide⟩) (atomRight ⟨3700,by decide⟩) := by
  have hs : atomSpan ⟨3700,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3700,by decide⟩ = (⟨28571789501,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3700,by decide⟩ = (⟨446439313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3700_0_0j0
  · exact n3700_0_0j1
  · exact n3700_0_0j2
  · exact n3700_0_0j3
  · exact n3700_0_0j4
  · exact n3700_0_0j5
  · exact n3700_0_0j6
  · exact n3700_0_0j7
  · exact n3700_0_0j8
  · exact n3700_0_0j9
  · exact n3700_0_0j10
private theorem n3701_0_0j0 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t0
private theorem n3701_0_0j1 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t1
private theorem n3701_0_0j2 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t2
private theorem n3701_0_0j3 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t3
private theorem n3701_0_0j5 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t5
private theorem n3701_0_0j6 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3701_0_0v (fun _ => activeSpan126) n3701_0_0t6
private theorem n3701_0_0j7 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t7
private theorem n3701_0_0j8 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t8
private theorem n3701_0_0j9 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3701_0_0v (by simp) n3701_0_0t9
private theorem n3701_0_0j4 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3701_valid endpointValue3702_valid endpointPass3701_4
private theorem n3701_0_0j10 : SpanFeatureComponent (atomOwner ⟨3701,by decide⟩) 126 (⟨446439313,707788800,by decide,by decide⟩ : ℚ) (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3701_valid endpointValue3702_valid endpointPass3701_10
theorem atomReplay3701 : Numerics.SpanFeatureBounds (atomOwner ⟨3701,by decide⟩) (atomSpan ⟨3701,by decide⟩) (atomLeft ⟨3701,by decide⟩) (atomRight ⟨3701,by decide⟩) := by
  have hs : atomSpan ⟨3701,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3701,by decide⟩ = (⟨446439313,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3701,by decide⟩ = (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3701_0_0j0
  · exact n3701_0_0j1
  · exact n3701_0_0j2
  · exact n3701_0_0j3
  · exact n3701_0_0j4
  · exact n3701_0_0j5
  · exact n3701_0_0j6
  · exact n3701_0_0j7
  · exact n3701_0_0j8
  · exact n3701_0_0j9
  · exact n3701_0_0j10
private theorem n3702_0_0j0 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t0
private theorem n3702_0_0j1 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t1
private theorem n3702_0_0j2 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t2
private theorem n3702_0_0j3 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t3
private theorem n3702_0_0j5 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t5
private theorem n3702_0_0j6 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3702_0_0v (fun _ => activeSpan126) n3702_0_0t6
private theorem n3702_0_0j7 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t7
private theorem n3702_0_0j8 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t8
private theorem n3702_0_0j9 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3702_0_0v (by simp) n3702_0_0t9
private theorem n3702_0_0j4 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3702_valid endpointValue3703_valid endpointPass3702_4
private theorem n3702_0_0j10 : SpanFeatureComponent (atomOwner ⟨3702,by decide⟩) 126 (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3702_valid endpointValue3703_valid endpointPass3702_10
theorem atomReplay3702 : Numerics.SpanFeatureBounds (atomOwner ⟨3702,by decide⟩) (atomSpan ⟨3702,by decide⟩) (atomLeft ⟨3702,by decide⟩) (atomRight ⟨3702,by decide⟩) := by
  have hs : atomSpan ⟨3702,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3702,by decide⟩ = (⟨1058238657,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3702,by decide⟩ = (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3702_0_0j0
  · exact n3702_0_0j1
  · exact n3702_0_0j2
  · exact n3702_0_0j3
  · exact n3702_0_0j4
  · exact n3702_0_0j5
  · exact n3702_0_0j6
  · exact n3702_0_0j7
  · exact n3702_0_0j8
  · exact n3702_0_0j9
  · exact n3702_0_0j10
private theorem n3703_0_0j0 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t0
private theorem n3703_0_0j1 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t1
private theorem n3703_0_0j2 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t2
private theorem n3703_0_0j3 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t3
private theorem n3703_0_0j5 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t5
private theorem n3703_0_0j6 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3703_0_0v (fun _ => activeSpan126) n3703_0_0t6
private theorem n3703_0_0j7 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t7
private theorem n3703_0_0j8 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t8
private theorem n3703_0_0j9 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3703_0_0v (by simp) n3703_0_0t9
private theorem n3703_0_0j4 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3703_valid endpointValue3704_valid endpointPass3703_4
private theorem n3703_0_0j10 : SpanFeatureComponent (atomOwner ⟨3703,by decide⟩) 126 (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3703_valid endpointValue3704_valid endpointPass3703_10
theorem atomReplay3703 : Numerics.SpanFeatureBounds (atomOwner ⟨3703,by decide⟩) (atomSpan ⟨3703,by decide⟩) (atomLeft ⟨3703,by decide⟩) (atomRight ⟨3703,by decide⟩) := by
  have hs : atomSpan ⟨3703,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3703,by decide⟩ = (⟨3571596577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3703,by decide⟩ = (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3703_0_0j0
  · exact n3703_0_0j1
  · exact n3703_0_0j2
  · exact n3703_0_0j3
  · exact n3703_0_0j4
  · exact n3703_0_0j5
  · exact n3703_0_0j6
  · exact n3703_0_0j7
  · exact n3703_0_0j8
  · exact n3703_0_0j9
  · exact n3703_0_0j10
private theorem n3704_0_0j0 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t0
private theorem n3704_0_0j1 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t1
private theorem n3704_0_0j2 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t2
private theorem n3704_0_0j3 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t3
private theorem n3704_0_0j5 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t5
private theorem n3704_0_0j6 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3704_0_0v (fun _ => activeSpan126) n3704_0_0t6
private theorem n3704_0_0j7 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t7
private theorem n3704_0_0j8 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t8
private theorem n3704_0_0j9 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3704_0_0v (by simp) n3704_0_0t9
private theorem n3704_0_0j4 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3704_valid endpointValue3705_valid endpointPass3704_4
private theorem n3704_0_0j10 : SpanFeatureComponent (atomOwner ⟨3704,by decide⟩) 126 (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) (⟨4037,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3704_valid endpointValue3705_valid endpointPass3704_10
theorem atomReplay3704 : Numerics.SpanFeatureBounds (atomOwner ⟨3704,by decide⟩) (atomSpan ⟨3704,by decide⟩) (atomLeft ⟨3704,by decide⟩) (atomRight ⟨3704,by decide⟩) := by
  have hs : atomSpan ⟨3704,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3704,by decide⟩ = (⟨28573102657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3704,by decide⟩ = (⟨4037,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3704_0_0j0
  · exact n3704_0_0j1
  · exact n3704_0_0j2
  · exact n3704_0_0j3
  · exact n3704_0_0j4
  · exact n3704_0_0j5
  · exact n3704_0_0j6
  · exact n3704_0_0j7
  · exact n3704_0_0j8
  · exact n3704_0_0j9
  · exact n3704_0_0j10
private theorem n3705_0_0j0 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t0
private theorem n3705_0_0j1 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t1
private theorem n3705_0_0j2 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t2
private theorem n3705_0_0j3 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t3
private theorem n3705_0_0j5 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t5
private theorem n3705_0_0j6 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3705_0_0v (fun _ => activeSpan126) n3705_0_0t6
private theorem n3705_0_0j7 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t7
private theorem n3705_0_0j8 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t8
private theorem n3705_0_0j9 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3705_0_0v (by simp) n3705_0_0t9
private theorem n3705_0_0j4 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3705_valid endpointValue3706_valid endpointPass3705_4
private theorem n3705_0_0j10 : SpanFeatureComponent (atomOwner ⟨3705,by decide⟩) 126 (⟨4037,6400,by decide,by decide⟩ : ℚ) (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3705_valid endpointValue3706_valid endpointPass3705_10
theorem atomReplay3705 : Numerics.SpanFeatureBounds (atomOwner ⟨3705,by decide⟩) (atomSpan ⟨3705,by decide⟩) (atomLeft ⟨3705,by decide⟩) (atomRight ⟨3705,by decide⟩) := by
  have hs : atomSpan ⟨3705,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3705,by decide⟩ = (⟨4037,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3705,by decide⟩ = (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3705_0_0j0
  · exact n3705_0_0j1
  · exact n3705_0_0j2
  · exact n3705_0_0j3
  · exact n3705_0_0j4
  · exact n3705_0_0j5
  · exact n3705_0_0j6
  · exact n3705_0_0j7
  · exact n3705_0_0j8
  · exact n3705_0_0j9
  · exact n3705_0_0j10
private theorem n3706_0_0j0 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t0
private theorem n3706_0_0j1 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t1
private theorem n3706_0_0j2 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t2
private theorem n3706_0_0j3 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t3
private theorem n3706_0_0j5 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t5
private theorem n3706_0_0j6 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3706_0_0v (fun _ => activeSpan126) n3706_0_0t6
private theorem n3706_0_0j7 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t7
private theorem n3706_0_0j8 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t8
private theorem n3706_0_0j9 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3706_0_0v (by simp) n3706_0_0t9
private theorem n3706_0_0j4 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3706_valid endpointValue3707_valid endpointPass3706_4
private theorem n3706_0_0j10 : SpanFeatureComponent (atomOwner ⟨3706,by decide⟩) 126 (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3706_valid endpointValue3707_valid endpointPass3706_10
theorem atomReplay3706 : Numerics.SpanFeatureBounds (atomOwner ⟨3706,by decide⟩) (atomSpan ⟨3706,by decide⟩) (atomLeft ⟨3706,by decide⟩) (atomRight ⟨3706,by decide⟩) := by
  have hs : atomSpan ⟨3706,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3706,by decide⟩ = (⟨28573766207,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3706,by decide⟩ = (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3706_0_0j0
  · exact n3706_0_0j1
  · exact n3706_0_0j2
  · exact n3706_0_0j3
  · exact n3706_0_0j4
  · exact n3706_0_0j5
  · exact n3706_0_0j6
  · exact n3706_0_0j7
  · exact n3706_0_0j8
  · exact n3706_0_0j9
  · exact n3706_0_0j10
private theorem n3707_0_0j0 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t0
private theorem n3707_0_0j1 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t1
private theorem n3707_0_0j2 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t2
private theorem n3707_0_0j3 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t3
private theorem n3707_0_0j5 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t5
private theorem n3707_0_0j6 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3707_0_0v (fun _ => activeSpan126) n3707_0_0t6
private theorem n3707_0_0j7 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t7
private theorem n3707_0_0j8 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t8
private theorem n3707_0_0j9 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3707_0_0v (by simp) n3707_0_0t9
private theorem n3707_0_0j4 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3707_valid endpointValue3708_valid endpointPass3707_4
private theorem n3707_0_0j10 : SpanFeatureComponent (atomOwner ⟨3707,by decide⟩) 126 (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3707_valid endpointValue3708_valid endpointPass3707_10
theorem atomReplay3707 : Numerics.SpanFeatureBounds (atomOwner ⟨3707,by decide⟩) (atomSpan ⟨3707,by decide⟩) (atomLeft ⟨3707,by decide⟩) (atomRight ⟨3707,by decide⟩) := by
  have hs : atomSpan ⟨3707,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3707,by decide⟩ = (⟨3571762463,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3707,by decide⟩ = (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3707_0_0j0
  · exact n3707_0_0j1
  · exact n3707_0_0j2
  · exact n3707_0_0j3
  · exact n3707_0_0j4
  · exact n3707_0_0j5
  · exact n3707_0_0j6
  · exact n3707_0_0j7
  · exact n3707_0_0j8
  · exact n3707_0_0j9
  · exact n3707_0_0j10
private theorem n3708_0_0j0 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t0
private theorem n3708_0_0j1 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t1
private theorem n3708_0_0j2 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t2
private theorem n3708_0_0j3 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t3
private theorem n3708_0_0j5 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t5
private theorem n3708_0_0j6 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3708_0_0v (fun _ => activeSpan126) n3708_0_0t6
private theorem n3708_0_0j7 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t7
private theorem n3708_0_0j8 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t8
private theorem n3708_0_0j9 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3708_0_0v (by simp) n3708_0_0t9
private theorem n3708_0_0j4 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3708_valid endpointValue3709_valid endpointPass3708_4
private theorem n3708_0_0j10 : SpanFeatureComponent (atomOwner ⟨3708,by decide⟩) 126 (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) (⟨446480783,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3708_valid endpointValue3709_valid endpointPass3708_10
theorem atomReplay3708 : Numerics.SpanFeatureBounds (atomOwner ⟨3708,by decide⟩) (atomSpan ⟨3708,by decide⟩) (atomLeft ⟨3708,by decide⟩) (atomRight ⟨3708,by decide⟩) := by
  have hs : atomSpan ⟨3708,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3708,by decide⟩ = (⟨1058312383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3708,by decide⟩ = (⟨446480783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3708_0_0j0
  · exact n3708_0_0j1
  · exact n3708_0_0j2
  · exact n3708_0_0j3
  · exact n3708_0_0j4
  · exact n3708_0_0j5
  · exact n3708_0_0j6
  · exact n3708_0_0j7
  · exact n3708_0_0j8
  · exact n3708_0_0j9
  · exact n3708_0_0j10
private theorem n3709_0_0j0 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t0
private theorem n3709_0_0j1 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t1
private theorem n3709_0_0j2 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t2
private theorem n3709_0_0j3 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t3
private theorem n3709_0_0j5 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t5
private theorem n3709_0_0j6 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3709_0_0v (fun _ => activeSpan126) n3709_0_0t6
private theorem n3709_0_0j7 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t7
private theorem n3709_0_0j8 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t8
private theorem n3709_0_0j9 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3709_0_0v (by simp) n3709_0_0t9
private theorem n3709_0_0j4 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3709_valid endpointValue3710_valid endpointPass3709_4
private theorem n3709_0_0j10 : SpanFeatureComponent (atomOwner ⟨3709,by decide⟩) 126 (⟨446480783,707788800,by decide,by decide⟩ : ℚ) (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3709_valid endpointValue3710_valid endpointPass3709_10
theorem atomReplay3709 : Numerics.SpanFeatureBounds (atomOwner ⟨3709,by decide⟩) (atomSpan ⟨3709,by decide⟩) (atomLeft ⟨3709,by decide⟩) (atomRight ⟨3709,by decide⟩) := by
  have hs : atomSpan ⟨3709,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3709,by decide⟩ = (⟨446480783,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3709,by decide⟩ = (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3709_0_0j0
  · exact n3709_0_0j1
  · exact n3709_0_0j2
  · exact n3709_0_0j3
  · exact n3709_0_0j4
  · exact n3709_0_0j5
  · exact n3709_0_0j6
  · exact n3709_0_0j7
  · exact n3709_0_0j8
  · exact n3709_0_0j9
  · exact n3709_0_0j10
private theorem n3710_0_0j0 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t0
private theorem n3710_0_0j1 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t1
private theorem n3710_0_0j2 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t2
private theorem n3710_0_0j3 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t3
private theorem n3710_0_0j5 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t5
private theorem n3710_0_0j6 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3710_0_0v (fun _ => activeSpan126) n3710_0_0t6
private theorem n3710_0_0j7 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t7
private theorem n3710_0_0j8 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t8
private theorem n3710_0_0j9 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3710_0_0v (by simp) n3710_0_0t9
private theorem n3710_0_0j4 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3710_valid endpointValue3711_valid endpointPass3710_4
private theorem n3710_0_0j10 : SpanFeatureComponent (atomOwner ⟨3710,by decide⟩) 126 (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) (⟨132293727,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3710_valid endpointValue3711_valid endpointPass3710_10
theorem atomReplay3710 : Numerics.SpanFeatureBounds (atomOwner ⟨3710,by decide⟩) (atomSpan ⟨3710,by decide⟩) (atomLeft ⟨3710,by decide⟩) (atomRight ⟨3710,by decide⟩) := by
  have hs : atomSpan ⟨3710,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3710,by decide⟩ = (⟨28575107011,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3710,by decide⟩ = (⟨132293727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3710_0_0j0
  · exact n3710_0_0j1
  · exact n3710_0_0j2
  · exact n3710_0_0j3
  · exact n3710_0_0j4
  · exact n3710_0_0j5
  · exact n3710_0_0j6
  · exact n3710_0_0j7
  · exact n3710_0_0j8
  · exact n3710_0_0j9
  · exact n3710_0_0j10
private theorem n3711_0_0j0 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t0
private theorem n3711_0_0j1 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t1
private theorem n3711_0_0j2 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t2
private theorem n3711_0_0j3 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t3
private theorem n3711_0_0j5 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t5
private theorem n3711_0_0j6 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n3711_0_0v (fun _ => activeSpan126) n3711_0_0t6
private theorem n3711_0_0j7 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t7
private theorem n3711_0_0j8 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t8
private theorem n3711_0_0j9 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3711_0_0v (by simp) n3711_0_0t9
private theorem n3711_0_0j4 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3711_valid endpointValue3712_valid endpointPass3711_4
private theorem n3711_0_0j10 : SpanFeatureComponent (atomOwner ⟨3711,by decide⟩) 126 (⟨132293727,209715200,by decide,by decide⟩ : ℚ) (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3711_valid endpointValue3712_valid endpointPass3711_10
theorem atomReplay3711 : Numerics.SpanFeatureBounds (atomOwner ⟨3711,by decide⟩) (atomSpan ⟨3711,by decide⟩) (atomLeft ⟨3711,by decide⟩) (atomRight ⟨3711,by decide⟩) := by
  have hs : atomSpan ⟨3711,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨3711,by decide⟩ = (⟨132293727,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3711,by decide⟩ = (⟨28575784169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3711_0_0j0
  · exact n3711_0_0j1
  · exact n3711_0_0j2
  · exact n3711_0_0j3
  · exact n3711_0_0j4
  · exact n3711_0_0j5
  · exact n3711_0_0j6
  · exact n3711_0_0j7
  · exact n3711_0_0j8
  · exact n3711_0_0j9
  · exact n3711_0_0j10

theorem replayPart115 : CoversIndices AtomReplayed 3680 3712 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3680 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3680
  · intro h
    exact atomReplay3681
  · intro h
    exact atomReplay3682
  · intro h
    exact atomReplay3683
  · intro h
    exact atomReplay3684
  · intro h
    exact atomReplay3685
  · intro h
    exact atomReplay3686
  · intro h
    exact atomReplay3687
  · intro h
    exact atomReplay3688
  · intro h
    exact atomReplay3689
  · intro h
    exact atomReplay3690
  · intro h
    exact atomReplay3691
  · intro h
    exact atomReplay3692
  · intro h
    exact atomReplay3693
  · intro h
    exact atomReplay3694
  · intro h
    exact atomReplay3695
  · intro h
    exact atomReplay3696
  · intro h
    exact atomReplay3697
  · intro h
    exact atomReplay3698
  · intro h
    exact atomReplay3699
  · intro h
    exact atomReplay3700
  · intro h
    exact atomReplay3701
  · intro h
    exact atomReplay3702
  · intro h
    exact atomReplay3703
  · intro h
    exact atomReplay3704
  · intro h
    exact atomReplay3705
  · intro h
    exact atomReplay3706
  · intro h
    exact atomReplay3707
  · intro h
    exact atomReplay3708
  · intro h
    exact atomReplay3709
  · intro h
    exact atomReplay3710
  · intro h
    exact atomReplay3711
end Frankl.CertificateFeature
