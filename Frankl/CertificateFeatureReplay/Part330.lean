import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part330
import Frankl.CertificateFeatureReplay.Part328
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10560_0_0j0 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t0
private theorem n10560_0_0j1 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t1
private theorem n10560_0_0j2 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t2
private theorem n10560_0_0j3 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t3
private theorem n10560_0_0j5 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t5
private theorem n10560_0_0j6 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10560_0_0v (fun _ => activeSpan137) n10560_0_0t6
private theorem n10560_0_0j7 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t7
private theorem n10560_0_0j8 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t8
private theorem n10560_0_0j9 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10560_0_0v (by simp) n10560_0_0t9
private theorem n10560_0_0j4 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10560_valid endpointValue10561_valid endpointPass10560_4
private theorem n10560_0_0j10 : SpanFeatureComponent (atomOwner ⟨10560,by decide⟩) 137 (⟨18001239,26214400,by decide,by decide⟩ : ℚ) (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10560_valid endpointValue10561_valid endpointPass10560_10
theorem atomReplay10560 : Numerics.SpanFeatureBounds (atomOwner ⟨10560,by decide⟩) (atomSpan ⟨10560,by decide⟩) (atomLeft ⟨10560,by decide⟩) (atomRight ⟨10560,by decide⟩) := by
  have hs : atomSpan ⟨10560,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10560,by decide⟩ = (⟨18001239,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10560,by decide⟩ = (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10560_0_0j0
  · exact n10560_0_0j1
  · exact n10560_0_0j2
  · exact n10560_0_0j3
  · exact n10560_0_0j4
  · exact n10560_0_0j5
  · exact n10560_0_0j6
  · exact n10560_0_0j7
  · exact n10560_0_0j8
  · exact n10560_0_0j9
  · exact n10560_0_0j10
private theorem n10561_0_0j0 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t0
private theorem n10561_0_0j1 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t1
private theorem n10561_0_0j2 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t2
private theorem n10561_0_0j3 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t3
private theorem n10561_0_0j5 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t5
private theorem n10561_0_0j6 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10561_0_0v (fun _ => activeSpan137) n10561_0_0t6
private theorem n10561_0_0j7 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t7
private theorem n10561_0_0j8 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t8
private theorem n10561_0_0j9 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10561_0_0v (by simp) n10561_0_0t9
private theorem n10561_0_0j4 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10561_valid endpointValue10562_valid endpointPass10561_4
private theorem n10561_0_0j10 : SpanFeatureComponent (atomOwner ⟨10561,by decide⟩) 137 (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10561_valid endpointValue10562_valid endpointPass10561_10
theorem atomReplay10561 : Numerics.SpanFeatureBounds (atomOwner ⟨10561,by decide⟩) (atomSpan ⟨10561,by decide⟩) (atomLeft ⟨10561,by decide⟩) (atomRight ⟨10561,by decide⟩) := by
  have hs : atomSpan ⟨10561,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10561,by decide⟩ = (⟨31106562443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10561,by decide⟩ = (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10561_0_0j0
  · exact n10561_0_0j1
  · exact n10561_0_0j2
  · exact n10561_0_0j3
  · exact n10561_0_0j4
  · exact n10561_0_0j5
  · exact n10561_0_0j6
  · exact n10561_0_0j7
  · exact n10561_0_0j8
  · exact n10561_0_0j9
  · exact n10561_0_0j10
private theorem n10562_0_0j0 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t0
private theorem n10562_0_0j1 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t1
private theorem n10562_0_0j2 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t2
private theorem n10562_0_0j3 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t3
private theorem n10562_0_0j5 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t5
private theorem n10562_0_0j6 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10562_0_0v (fun _ => activeSpan137) n10562_0_0t6
private theorem n10562_0_0j7 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t7
private theorem n10562_0_0j8 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t8
private theorem n10562_0_0j9 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10562_0_0v (by simp) n10562_0_0t9
private theorem n10562_0_0j4 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10562_valid endpointValue10563_valid endpointPass10562_4
private theorem n10562_0_0j10 : SpanFeatureComponent (atomOwner ⟨10562,by decide⟩) 137 (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10562_valid endpointValue10563_valid endpointPass10562_10
theorem atomReplay10562 : Numerics.SpanFeatureBounds (atomOwner ⟨10562,by decide⟩) (atomSpan ⟨10562,by decide⟩) (atomLeft ⟨10562,by decide⟩) (atomRight ⟨10562,by decide⟩) := by
  have hs : atomSpan ⟨10562,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10562,by decide⟩ = (⟨3888373049,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10562,by decide⟩ = (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10562_0_0j0
  · exact n10562_0_0j1
  · exact n10562_0_0j2
  · exact n10562_0_0j3
  · exact n10562_0_0j4
  · exact n10562_0_0j5
  · exact n10562_0_0j6
  · exact n10562_0_0j7
  · exact n10562_0_0j8
  · exact n10562_0_0j9
  · exact n10562_0_0j10
private theorem n10563_0_0j0 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t0
private theorem n10563_0_0j1 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t1
private theorem n10563_0_0j2 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t2
private theorem n10563_0_0j3 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t3
private theorem n10563_0_0j5 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t5
private theorem n10563_0_0j6 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10563_0_0v (fun _ => activeSpan137) n10563_0_0t6
private theorem n10563_0_0j7 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t7
private theorem n10563_0_0j8 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t8
private theorem n10563_0_0j9 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10563_0_0v (by simp) n10563_0_0t9
private theorem n10563_0_0j4 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10563_valid endpointValue10564_valid endpointPass10563_4
private theorem n10563_0_0j10 : SpanFeatureComponent (atomOwner ⟨10563,by decide⟩) 137 (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) (⟨1518937,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10563_valid endpointValue10564_valid endpointPass10563_10
theorem atomReplay10563 : Numerics.SpanFeatureBounds (atomOwner ⟨10563,by decide⟩) (atomSpan ⟨10563,by decide⟩) (atomLeft ⟨10563,by decide⟩) (atomRight ⟨10563,by decide⟩) := by
  have hs : atomSpan ⟨10563,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10563,by decide⟩ = (⟨1152126179,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10563,by decide⟩ = (⟨1518937,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10563_0_0j0
  · exact n10563_0_0j1
  · exact n10563_0_0j2
  · exact n10563_0_0j3
  · exact n10563_0_0j4
  · exact n10563_0_0j5
  · exact n10563_0_0j6
  · exact n10563_0_0j7
  · exact n10563_0_0j8
  · exact n10563_0_0j9
  · exact n10563_0_0j10
private theorem n10564_0_0j0 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t0
private theorem n10564_0_0j1 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t1
private theorem n10564_0_0j2 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t2
private theorem n10564_0_0j3 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t3
private theorem n10564_0_0j5 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t5
private theorem n10564_0_0j6 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10564_0_0v (fun _ => activeSpan137) n10564_0_0t6
private theorem n10564_0_0j7 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t7
private theorem n10564_0_0j8 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t8
private theorem n10564_0_0j9 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10564_0_0v (by simp) n10564_0_0t9
private theorem n10564_0_0j4 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10564_valid endpointValue10565_valid endpointPass10564_4
private theorem n10564_0_0j10 : SpanFeatureComponent (atomOwner ⟨10564,by decide⟩) 137 (⟨1518937,2211840,by decide,by decide⟩ : ℚ) (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10564_valid endpointValue10565_valid endpointPass10564_10
theorem atomReplay10564 : Numerics.SpanFeatureBounds (atomOwner ⟨10564,by decide⟩) (atomSpan ⟨10564,by decide⟩) (atomLeft ⟨10564,by decide⟩) (atomRight ⟨10564,by decide⟩) := by
  have hs : atomSpan ⟨10564,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10564,by decide⟩ = (⟨1518937,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10564,by decide⟩ = (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10564_0_0j0
  · exact n10564_0_0j1
  · exact n10564_0_0j2
  · exact n10564_0_0j3
  · exact n10564_0_0j4
  · exact n10564_0_0j5
  · exact n10564_0_0j6
  · exact n10564_0_0j7
  · exact n10564_0_0j8
  · exact n10564_0_0j9
  · exact n10564_0_0j10
private theorem n10565_0_0j0 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t0
private theorem n10565_0_0j1 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t1
private theorem n10565_0_0j2 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t2
private theorem n10565_0_0j3 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t3
private theorem n10565_0_0j5 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t5
private theorem n10565_0_0j6 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10565_0_0v (fun _ => activeSpan137) n10565_0_0t6
private theorem n10565_0_0j7 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t7
private theorem n10565_0_0j8 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t8
private theorem n10565_0_0j9 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10565_0_0v (by simp) n10565_0_0t9
private theorem n10565_0_0j4 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10565_valid endpointValue10566_valid endpointPass10565_4
private theorem n10565_0_0j10 : SpanFeatureComponent (atomOwner ⟨10565,by decide⟩) 137 (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) (⟨144021653,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10565_valid endpointValue10566_valid endpointPass10565_10
theorem atomReplay10565 : Numerics.SpanFeatureBounds (atomOwner ⟨10565,by decide⟩) (atomSpan ⟨10565,by decide⟩) (atomLeft ⟨10565,by decide⟩) (atomRight ⟨10565,by decide⟩) := by
  have hs : atomSpan ⟨10565,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10565,by decide⟩ = (⟨31108253167,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10565,by decide⟩ = (⟨144021653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10565_0_0j0
  · exact n10565_0_0j1
  · exact n10565_0_0j2
  · exact n10565_0_0j3
  · exact n10565_0_0j4
  · exact n10565_0_0j5
  · exact n10565_0_0j6
  · exact n10565_0_0j7
  · exact n10565_0_0j8
  · exact n10565_0_0j9
  · exact n10565_0_0j10
private theorem n10566_0_0j0 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t0
private theorem n10566_0_0j1 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t1
private theorem n10566_0_0j2 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t2
private theorem n10566_0_0j3 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t3
private theorem n10566_0_0j5 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t5
private theorem n10566_0_0j6 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10566_0_0v (fun _ => activeSpan137) n10566_0_0t6
private theorem n10566_0_0j7 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t7
private theorem n10566_0_0j8 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t8
private theorem n10566_0_0j9 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10566_0_0v (by simp) n10566_0_0t9
private theorem n10566_0_0j4 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10566_valid endpointValue10567_valid endpointPass10566_4
private theorem n10566_0_0j10 : SpanFeatureComponent (atomOwner ⟨10566,by decide⟩) 137 (⟨144021653,209715200,by decide,by decide⟩ : ℚ) (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10566_valid endpointValue10567_valid endpointPass10566_10
theorem atomReplay10566 : Numerics.SpanFeatureBounds (atomOwner ⟨10566,by decide⟩) (atomSpan ⟨10566,by decide⟩) (atomLeft ⟨10566,by decide⟩) (atomRight ⟨10566,by decide⟩) := by
  have hs : atomSpan ⟨10566,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10566,by decide⟩ = (⟨144021653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10566,by decide⟩ = (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10566_0_0j0
  · exact n10566_0_0j1
  · exact n10566_0_0j2
  · exact n10566_0_0j3
  · exact n10566_0_0j4
  · exact n10566_0_0j5
  · exact n10566_0_0j6
  · exact n10566_0_0j7
  · exact n10566_0_0j8
  · exact n10566_0_0j9
  · exact n10566_0_0j10
private theorem n10567_0_0j0 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t0
private theorem n10567_0_0j1 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t1
private theorem n10567_0_0j2 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t2
private theorem n10567_0_0j3 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t3
private theorem n10567_0_0j5 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t5
private theorem n10567_0_0j6 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10567_0_0v (fun _ => activeSpan137) n10567_0_0t6
private theorem n10567_0_0j7 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t7
private theorem n10567_0_0j8 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t8
private theorem n10567_0_0j9 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10567_0_0v (by simp) n10567_0_0t9
private theorem n10567_0_0j4 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10567_valid endpointValue10568_valid endpointPass10567_4
private theorem n10567_0_0j10 : SpanFeatureComponent (atomOwner ⟨10567,by decide⟩) 137 (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) (⟨486086347,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10567_valid endpointValue10568_valid endpointPass10567_10
theorem atomReplay10567 : Numerics.SpanFeatureBounds (atomOwner ⟨10567,by decide⟩) (atomSpan ⟨10567,by decide⟩) (atomLeft ⟨10567,by decide⟩) (atomRight ⟨10567,by decide⟩) := by
  have hs : atomSpan ⟨10567,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10567,by decide⟩ = (⟨31109101397,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10567,by decide⟩ = (⟨486086347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10567_0_0j0
  · exact n10567_0_0j1
  · exact n10567_0_0j2
  · exact n10567_0_0j3
  · exact n10567_0_0j4
  · exact n10567_0_0j5
  · exact n10567_0_0j6
  · exact n10567_0_0j7
  · exact n10567_0_0j8
  · exact n10567_0_0j9
  · exact n10567_0_0j10
private theorem n10568_0_0j0 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t0
private theorem n10568_0_0j1 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t1
private theorem n10568_0_0j2 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t2
private theorem n10568_0_0j3 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t3
private theorem n10568_0_0j5 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t5
private theorem n10568_0_0j6 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10568_0_0v (fun _ => activeSpan137) n10568_0_0t6
private theorem n10568_0_0j7 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t7
private theorem n10568_0_0j8 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t8
private theorem n10568_0_0j9 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10568_0_0v (by simp) n10568_0_0t9
private theorem n10568_0_0j4 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10568_valid endpointValue10569_valid endpointPass10568_4
private theorem n10568_0_0j10 : SpanFeatureComponent (atomOwner ⟨10568,by decide⟩) 137 (⟨486086347,707788800,by decide,by decide⟩ : ℚ) (⟨46088817,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10568_valid endpointValue10569_valid endpointPass10568_10
theorem atomReplay10568 : Numerics.SpanFeatureBounds (atomOwner ⟨10568,by decide⟩) (atomSpan ⟨10568,by decide⟩) (atomLeft ⟨10568,by decide⟩) (atomRight ⟨10568,by decide⟩) := by
  have hs : atomSpan ⟨10568,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10568,by decide⟩ = (⟨486086347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10568,by decide⟩ = (⟨46088817,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10568_0_0j0
  · exact n10568_0_0j1
  · exact n10568_0_0j2
  · exact n10568_0_0j3
  · exact n10568_0_0j4
  · exact n10568_0_0j5
  · exact n10568_0_0j6
  · exact n10568_0_0j7
  · exact n10568_0_0j8
  · exact n10568_0_0j9
  · exact n10568_0_0j10
private theorem n10569_0_0j0 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t0
private theorem n10569_0_0j1 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t1
private theorem n10569_0_0j2 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t2
private theorem n10569_0_0j3 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t3
private theorem n10569_0_0j5 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t5
private theorem n10569_0_0j6 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10569_0_0v (fun _ => activeSpan137) n10569_0_0t6
private theorem n10569_0_0j7 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t7
private theorem n10569_0_0j8 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t8
private theorem n10569_0_0j9 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10569_0_0v (by simp) n10569_0_0t9
private theorem n10569_0_0j4 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10569_valid endpointValue10570_valid endpointPass10569_4
private theorem n10569_0_0j10 : SpanFeatureComponent (atomOwner ⟨10569,by decide⟩) 137 (⟨46088817,67108864,by decide,by decide⟩ : ℚ) (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10569_valid endpointValue10570_valid endpointPass10569_10
theorem atomReplay10569 : Numerics.SpanFeatureBounds (atomOwner ⟨10569,by decide⟩) (atomSpan ⟨10569,by decide⟩) (atomLeft ⟨10569,by decide⟩) (atomRight ⟨10569,by decide⟩) := by
  have hs : atomSpan ⟨10569,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10569,by decide⟩ = (⟨46088817,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10569,by decide⟩ = (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10569_0_0j0
  · exact n10569_0_0j1
  · exact n10569_0_0j2
  · exact n10569_0_0j3
  · exact n10569_0_0j4
  · exact n10569_0_0j5
  · exact n10569_0_0j6
  · exact n10569_0_0j7
  · exact n10569_0_0j8
  · exact n10569_0_0j9
  · exact n10569_0_0j10
private theorem n10570_0_0j0 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t0
private theorem n10570_0_0j1 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t1
private theorem n10570_0_0j2 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t2
private theorem n10570_0_0j3 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t3
private theorem n10570_0_0j5 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t5
private theorem n10570_0_0j6 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10570_0_0v (fun _ => activeSpan137) n10570_0_0t6
private theorem n10570_0_0j7 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t7
private theorem n10570_0_0j8 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t8
private theorem n10570_0_0j9 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10570_0_0v (by simp) n10570_0_0t9
private theorem n10570_0_0j4 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10570_valid endpointValue10571_valid endpointPass10570_4
private theorem n10570_0_0j10 : SpanFeatureComponent (atomOwner ⟨10570,by decide⟩) 137 (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10570_valid endpointValue10571_valid endpointPass10570_10
theorem atomReplay10570 : Numerics.SpanFeatureBounds (atomOwner ⟨10570,by decide⟩) (atomSpan ⟨10570,by decide⟩) (atomLeft ⟨10570,by decide⟩) (atomRight ⟨10570,by decide⟩) := by
  have hs : atomSpan ⟨10570,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10570,by decide⟩ = (⟨3888797149,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10570,by decide⟩ = (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10570_0_0j0
  · exact n10570_0_0j1
  · exact n10570_0_0j2
  · exact n10570_0_0j3
  · exact n10570_0_0j4
  · exact n10570_0_0j5
  · exact n10570_0_0j6
  · exact n10570_0_0j7
  · exact n10570_0_0j8
  · exact n10570_0_0j9
  · exact n10570_0_0j10
private theorem n10571_0_0j0 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t0
private theorem n10571_0_0j1 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t1
private theorem n10571_0_0j2 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t2
private theorem n10571_0_0j3 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t3
private theorem n10571_0_0j5 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t5
private theorem n10571_0_0j6 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10571_0_0v (fun _ => activeSpan137) n10571_0_0t6
private theorem n10571_0_0j7 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t7
private theorem n10571_0_0j8 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t8
private theorem n10571_0_0j9 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10571_0_0v (by simp) n10571_0_0t9
private theorem n10571_0_0j4 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10571_valid endpointValue10572_valid endpointPass10571_4
private theorem n10571_0_0j10 : SpanFeatureComponent (atomOwner ⟨10571,by decide⟩) 137 (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) (⟨2250523,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10571_valid endpointValue10572_valid endpointPass10571_10
theorem atomReplay10571 : Numerics.SpanFeatureBounds (atomOwner ⟨10571,by decide⟩) (atomSpan ⟨10571,by decide⟩) (atomLeft ⟨10571,by decide⟩) (atomRight ⟨10571,by decide⟩) := by
  have hs : atomSpan ⟨10571,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10571,by decide⟩ = (⟨31110803353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10571,by decide⟩ = (⟨2250523,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10571_0_0j0
  · exact n10571_0_0j1
  · exact n10571_0_0j2
  · exact n10571_0_0j3
  · exact n10571_0_0j4
  · exact n10571_0_0j5
  · exact n10571_0_0j6
  · exact n10571_0_0j7
  · exact n10571_0_0j8
  · exact n10571_0_0j9
  · exact n10571_0_0j10
private theorem n10572_0_0j0 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t0
private theorem n10572_0_0j1 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t1
private theorem n10572_0_0j2 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t2
private theorem n10572_0_0j3 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t3
private theorem n10572_0_0j5 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t5
private theorem n10572_0_0j6 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10572_0_0v (fun _ => activeSpan137) n10572_0_0t6
private theorem n10572_0_0j7 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t7
private theorem n10572_0_0j8 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t8
private theorem n10572_0_0j9 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10572_0_0v (by simp) n10572_0_0t9
private theorem n10572_0_0j4 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10572_valid endpointValue10573_valid endpointPass10572_4
private theorem n10572_0_0j10 : SpanFeatureComponent (atomOwner ⟨10572,by decide⟩) 137 (⟨2250523,3276800,by decide,by decide⟩ : ℚ) (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10572_valid endpointValue10573_valid endpointPass10572_10
theorem atomReplay10572 : Numerics.SpanFeatureBounds (atomOwner ⟨10572,by decide⟩) (atomSpan ⟨10572,by decide⟩) (atomLeft ⟨10572,by decide⟩) (atomRight ⟨10572,by decide⟩) := by
  have hs : atomSpan ⟨10572,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10572,by decide⟩ = (⟨2250523,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10572,by decide⟩ = (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10572_0_0j0
  · exact n10572_0_0j1
  · exact n10572_0_0j2
  · exact n10572_0_0j3
  · exact n10572_0_0j4
  · exact n10572_0_0j5
  · exact n10572_0_0j6
  · exact n10572_0_0j7
  · exact n10572_0_0j8
  · exact n10572_0_0j9
  · exact n10572_0_0j10
private theorem n10573_0_0j0 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t0
private theorem n10573_0_0j1 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t1
private theorem n10573_0_0j2 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t2
private theorem n10573_0_0j3 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t3
private theorem n10573_0_0j5 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t5
private theorem n10573_0_0j6 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10573_0_0v (fun _ => activeSpan137) n10573_0_0t6
private theorem n10573_0_0j7 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t7
private theorem n10573_0_0j8 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t8
private theorem n10573_0_0j9 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10573_0_0v (by simp) n10573_0_0t9
private theorem n10573_0_0j4 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10573_valid endpointValue10574_valid endpointPass10573_4
private theorem n10573_0_0j10 : SpanFeatureComponent (atomOwner ⟨10573,by decide⟩) 137 (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10573_valid endpointValue10574_valid endpointPass10573_10
theorem atomReplay10573 : Numerics.SpanFeatureBounds (atomOwner ⟨10573,by decide⟩) (atomSpan ⟨10573,by decide⟩) (atomLeft ⟨10573,by decide⟩) (atomRight ⟨10573,by decide⟩) := by
  have hs : atomSpan ⟨10573,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10573,by decide⟩ = (⟨31111656983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10573,by decide⟩ = (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10573_0_0j0
  · exact n10573_0_0j1
  · exact n10573_0_0j2
  · exact n10573_0_0j3
  · exact n10573_0_0j4
  · exact n10573_0_0j5
  · exact n10573_0_0j6
  · exact n10573_0_0j7
  · exact n10573_0_0j8
  · exact n10573_0_0j9
  · exact n10573_0_0j10
private theorem n10574_0_0j0 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t0
private theorem n10574_0_0j1 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t1
private theorem n10574_0_0j2 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t2
private theorem n10574_0_0j3 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t3
private theorem n10574_0_0j5 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t5
private theorem n10574_0_0j6 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10574_0_0v (fun _ => activeSpan137) n10574_0_0t6
private theorem n10574_0_0j7 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t7
private theorem n10574_0_0j8 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t8
private theorem n10574_0_0j9 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10574_0_0v (by simp) n10574_0_0t9
private theorem n10574_0_0j4 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10574_valid endpointValue10575_valid endpointPass10574_4
private theorem n10574_0_0j10 : SpanFeatureComponent (atomOwner ⟨10574,by decide⟩) 137 (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10574_valid endpointValue10575_valid endpointPass10574_10
theorem atomReplay10574 : Numerics.SpanFeatureBounds (atomOwner ⟨10574,by decide⟩) (atomSpan ⟨10574,by decide⟩) (atomLeft ⟨10574,by decide⟩) (atomRight ⟨10574,by decide⟩) := by
  have hs : atomSpan ⟨10574,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10574,by decide⟩ = (⟨777802111,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10574,by decide⟩ = (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10574_0_0j0
  · exact n10574_0_0j1
  · exact n10574_0_0j2
  · exact n10574_0_0j3
  · exact n10574_0_0j4
  · exact n10574_0_0j5
  · exact n10574_0_0j6
  · exact n10574_0_0j7
  · exact n10574_0_0j8
  · exact n10574_0_0j9
  · exact n10574_0_0j10
private theorem n10575_0_0j0 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t0
private theorem n10575_0_0j1 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t1
private theorem n10575_0_0j2 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t2
private theorem n10575_0_0j3 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t3
private theorem n10575_0_0j5 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t5
private theorem n10575_0_0j6 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10575_0_0v (fun _ => activeSpan137) n10575_0_0t6
private theorem n10575_0_0j7 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t7
private theorem n10575_0_0j8 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t8
private theorem n10575_0_0j9 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10575_0_0v (by simp) n10575_0_0t9
private theorem n10575_0_0j4 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10575_valid endpointValue10576_valid endpointPass10575_4
private theorem n10575_0_0j10 : SpanFeatureComponent (atomOwner ⟨10575,by decide⟩) 137 (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) (⟨486139697,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10575_valid endpointValue10576_valid endpointPass10575_10
theorem atomReplay10575 : Numerics.SpanFeatureBounds (atomOwner ⟨10575,by decide⟩) (atomSpan ⟨10575,by decide⟩) (atomLeft ⟨10575,by decide⟩) (atomRight ⟨10575,by decide⟩) := by
  have hs : atomSpan ⟨10575,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10575,by decide⟩ = (⟨1152315271,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10575,by decide⟩ = (⟨486139697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10575_0_0j0
  · exact n10575_0_0j1
  · exact n10575_0_0j2
  · exact n10575_0_0j3
  · exact n10575_0_0j4
  · exact n10575_0_0j5
  · exact n10575_0_0j6
  · exact n10575_0_0j7
  · exact n10575_0_0j8
  · exact n10575_0_0j9
  · exact n10575_0_0j10
private theorem n10576_0_0j0 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t0
private theorem n10576_0_0j1 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t1
private theorem n10576_0_0j2 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t2
private theorem n10576_0_0j3 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t3
private theorem n10576_0_0j5 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t5
private theorem n10576_0_0j6 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10576_0_0v (fun _ => activeSpan137) n10576_0_0t6
private theorem n10576_0_0j7 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t7
private theorem n10576_0_0j8 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t8
private theorem n10576_0_0j9 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10576_0_0v (by simp) n10576_0_0t9
private theorem n10576_0_0j4 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10576_valid endpointValue10577_valid endpointPass10576_4
private theorem n10576_0_0j10 : SpanFeatureComponent (atomOwner ⟨10576,by decide⟩) 137 (⟨486139697,707788800,by decide,by decide⟩ : ℚ) (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10576_valid endpointValue10577_valid endpointPass10576_10
theorem atomReplay10576 : Numerics.SpanFeatureBounds (atomOwner ⟨10576,by decide⟩) (atomSpan ⟨10576,by decide⟩) (atomLeft ⟨10576,by decide⟩) (atomRight ⟨10576,by decide⟩) := by
  have hs : atomSpan ⟨10576,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10576,by decide⟩ = (⟨486139697,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10576,by decide⟩ = (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10576_0_0j0
  · exact n10576_0_0j1
  · exact n10576_0_0j2
  · exact n10576_0_0j3
  · exact n10576_0_0j4
  · exact n10576_0_0j5
  · exact n10576_0_0j6
  · exact n10576_0_0j7
  · exact n10576_0_0j8
  · exact n10576_0_0j9
  · exact n10576_0_0j10
private theorem n10577_0_0j0 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t0
private theorem n10577_0_0j1 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t1
private theorem n10577_0_0j2 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t2
private theorem n10577_0_0j3 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t3
private theorem n10577_0_0j5 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t5
private theorem n10577_0_0j6 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10577_0_0v (fun _ => activeSpan137) n10577_0_0t6
private theorem n10577_0_0j7 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t7
private theorem n10577_0_0j8 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t8
private theorem n10577_0_0j9 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10577_0_0v (by simp) n10577_0_0t9
private theorem n10577_0_0j4 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10577_valid endpointValue10578_valid endpointPass10577_4
private theorem n10577_0_0j10 : SpanFeatureComponent (atomOwner ⟨10577,by decide⟩) 137 (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) (⟨144045363,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10577_valid endpointValue10578_valid endpointPass10577_10
theorem atomReplay10577 : Numerics.SpanFeatureBounds (atomOwner ⟨10577,by decide⟩) (atomSpan ⟨10577,by decide⟩) (atomLeft ⟨10577,by decide⟩) (atomRight ⟨10577,by decide⟩) := by
  have hs : atomSpan ⟨10577,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10577,by decide⟩ = (⟨31113369307,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10577,by decide⟩ = (⟨144045363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10577_0_0j0
  · exact n10577_0_0j1
  · exact n10577_0_0j2
  · exact n10577_0_0j3
  · exact n10577_0_0j4
  · exact n10577_0_0j5
  · exact n10577_0_0j6
  · exact n10577_0_0j7
  · exact n10577_0_0j8
  · exact n10577_0_0j9
  · exact n10577_0_0j10
private theorem n10578_0_0j0 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t0
private theorem n10578_0_0j1 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t1
private theorem n10578_0_0j2 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t2
private theorem n10578_0_0j3 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t3
private theorem n10578_0_0j5 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t5
private theorem n10578_0_0j6 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10578_0_0v (fun _ => activeSpan137) n10578_0_0t6
private theorem n10578_0_0j7 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t7
private theorem n10578_0_0j8 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t8
private theorem n10578_0_0j9 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10578_0_0v (by simp) n10578_0_0t9
private theorem n10578_0_0j4 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10578_valid endpointValue10579_valid endpointPass10578_4
private theorem n10578_0_0j10 : SpanFeatureComponent (atomOwner ⟨10578,by decide⟩) 137 (⟨144045363,209715200,by decide,by decide⟩ : ℚ) (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10578_valid endpointValue10579_valid endpointPass10578_10
theorem atomReplay10578 : Numerics.SpanFeatureBounds (atomOwner ⟨10578,by decide⟩) (atomSpan ⟨10578,by decide⟩) (atomLeft ⟨10578,by decide⟩) (atomRight ⟨10578,by decide⟩) := by
  have hs : atomSpan ⟨10578,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10578,by decide⟩ = (⟨144045363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10578,by decide⟩ = (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10578_0_0j0
  · exact n10578_0_0j1
  · exact n10578_0_0j2
  · exact n10578_0_0j3
  · exact n10578_0_0j4
  · exact n10578_0_0j5
  · exact n10578_0_0j6
  · exact n10578_0_0j7
  · exact n10578_0_0j8
  · exact n10578_0_0j9
  · exact n10578_0_0j10
private theorem n10579_0_0j0 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t0
private theorem n10579_0_0j1 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t1
private theorem n10579_0_0j2 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t2
private theorem n10579_0_0j3 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t3
private theorem n10579_0_0j5 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t5
private theorem n10579_0_0j6 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10579_0_0v (fun _ => activeSpan137) n10579_0_0t6
private theorem n10579_0_0j7 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t7
private theorem n10579_0_0j8 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t8
private theorem n10579_0_0j9 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10579_0_0v (by simp) n10579_0_0t9
private theorem n10579_0_0j4 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10579_valid endpointValue10580_valid endpointPass10579_4
private theorem n10579_0_0j10 : SpanFeatureComponent (atomOwner ⟨10579,by decide⟩) 137 (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) (⟨118693,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10579_valid endpointValue10580_valid endpointPass10579_10
theorem atomReplay10579 : Numerics.SpanFeatureBounds (atomOwner ⟨10579,by decide⟩) (atomSpan ⟨10579,by decide⟩) (atomLeft ⟨10579,by decide⟩) (atomRight ⟨10579,by decide⟩) := by
  have hs : atomSpan ⟨10579,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10579,by decide⟩ = (⟨6222845581,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10579,by decide⟩ = (⟨118693,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10579_0_0j0
  · exact n10579_0_0j1
  · exact n10579_0_0j2
  · exact n10579_0_0j3
  · exact n10579_0_0j4
  · exact n10579_0_0j5
  · exact n10579_0_0j6
  · exact n10579_0_0j7
  · exact n10579_0_0j8
  · exact n10579_0_0j9
  · exact n10579_0_0j10
private theorem n10580_0_0j0 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t0
private theorem n10580_0_0j1 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t1
private theorem n10580_0_0j2 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t2
private theorem n10580_0_0j3 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t3
private theorem n10580_0_0j5 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t5
private theorem n10580_0_0j6 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10580_0_0v (fun _ => activeSpan137) n10580_0_0t6
private theorem n10580_0_0j7 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t7
private theorem n10580_0_0j8 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t8
private theorem n10580_0_0j9 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10580_0_0v (by simp) n10580_0_0t9
private theorem n10580_0_0j4 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10580_valid endpointValue10581_valid endpointPass10580_4
private theorem n10580_0_0j10 : SpanFeatureComponent (atomOwner ⟨10580,by decide⟩) 137 (⟨118693,172800,by decide,by decide⟩ : ℚ) (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10580_valid endpointValue10581_valid endpointPass10580_10
theorem atomReplay10580 : Numerics.SpanFeatureBounds (atomOwner ⟨10580,by decide⟩) (atomSpan ⟨10580,by decide⟩) (atomLeft ⟨10580,by decide⟩) (atomRight ⟨10580,by decide⟩) := by
  have hs : atomSpan ⟨10580,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10580,by decide⟩ = (⟨118693,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10580,by decide⟩ = (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10580_0_0j0
  · exact n10580_0_0j1
  · exact n10580_0_0j2
  · exact n10580_0_0j3
  · exact n10580_0_0j4
  · exact n10580_0_0j5
  · exact n10580_0_0j6
  · exact n10580_0_0j7
  · exact n10580_0_0j8
  · exact n10580_0_0j9
  · exact n10580_0_0j10
private theorem n10581_0_0j0 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t0
private theorem n10581_0_0j1 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t1
private theorem n10581_0_0j2 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t2
private theorem n10581_0_0j3 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t3
private theorem n10581_0_0j5 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t5
private theorem n10581_0_0j6 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10581_0_0v (fun _ => activeSpan137) n10581_0_0t6
private theorem n10581_0_0j7 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t7
private theorem n10581_0_0j8 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t8
private theorem n10581_0_0j9 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10581_0_0v (by simp) n10581_0_0t9
private theorem n10581_0_0j4 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10581_valid endpointValue10582_valid endpointPass10581_4
private theorem n10581_0_0j10 : SpanFeatureComponent (atomOwner ⟨10581,by decide⟩) 137 (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10581_valid endpointValue10582_valid endpointPass10581_10
theorem atomReplay10581 : Numerics.SpanFeatureBounds (atomOwner ⟨10581,by decide⟩) (atomSpan ⟨10581,by decide⟩) (atomLeft ⟨10581,by decide⟩) (atomRight ⟨10581,by decide⟩) := by
  have hs : atomSpan ⟨10581,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10581,by decide⟩ = (⟨1152410669,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10581,by decide⟩ = (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10581_0_0j0
  · exact n10581_0_0j1
  · exact n10581_0_0j2
  · exact n10581_0_0j3
  · exact n10581_0_0j4
  · exact n10581_0_0j5
  · exact n10581_0_0j6
  · exact n10581_0_0j7
  · exact n10581_0_0j8
  · exact n10581_0_0j9
  · exact n10581_0_0j10
private theorem n10582_0_0j0 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t0
private theorem n10582_0_0j1 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t1
private theorem n10582_0_0j2 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t2
private theorem n10582_0_0j3 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t3
private theorem n10582_0_0j5 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t5
private theorem n10582_0_0j6 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10582_0_0v (fun _ => activeSpan137) n10582_0_0t6
private theorem n10582_0_0j7 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t7
private theorem n10582_0_0j8 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t8
private theorem n10582_0_0j9 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10582_0_0v (by simp) n10582_0_0t9
private theorem n10582_0_0j4 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10582_valid endpointValue10583_valid endpointPass10582_4
private theorem n10582_0_0j10 : SpanFeatureComponent (atomOwner ⟨10582,by decide⟩) 137 (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10582_valid endpointValue10583_valid endpointPass10582_10
theorem atomReplay10582 : Numerics.SpanFeatureBounds (atomOwner ⟨10582,by decide⟩) (atomSpan ⟨10582,by decide⟩) (atomLeft ⟨10582,by decide⟩) (atomRight ⟨10582,by decide⟩) := by
  have hs : atomSpan ⟨10582,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10582,by decide⟩ = (⟨3889439839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10582,by decide⟩ = (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10582_0_0j0
  · exact n10582_0_0j1
  · exact n10582_0_0j2
  · exact n10582_0_0j3
  · exact n10582_0_0j4
  · exact n10582_0_0j5
  · exact n10582_0_0j6
  · exact n10582_0_0j7
  · exact n10582_0_0j8
  · exact n10582_0_0j9
  · exact n10582_0_0j10
private theorem n10583_0_0j0 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t0
private theorem n10583_0_0j1 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t1
private theorem n10583_0_0j2 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t2
private theorem n10583_0_0j3 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t3
private theorem n10583_0_0j5 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t5
private theorem n10583_0_0j6 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10583_0_0v (fun _ => activeSpan137) n10583_0_0t6
private theorem n10583_0_0j7 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t7
private theorem n10583_0_0j8 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t8
private theorem n10583_0_0j9 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10583_0_0v (by simp) n10583_0_0t9
private theorem n10583_0_0j4 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10583_valid endpointValue10584_valid endpointPass10583_4
private theorem n10583_0_0j10 : SpanFeatureComponent (atomOwner ⟨10583,by decide⟩) 137 (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) (⟨3601433,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10583_valid endpointValue10584_valid endpointPass10583_10
theorem atomReplay10583 : Numerics.SpanFeatureBounds (atomOwner ⟨10583,by decide⟩) (atomSpan ⟨10583,by decide⟩) (atomLeft ⟨10583,by decide⟩) (atomRight ⟨10583,by decide⟩) := by
  have hs : atomSpan ⟨10583,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10583,by decide⟩ = (⟨31115949733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10583,by decide⟩ = (⟨3601433,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10583_0_0j0
  · exact n10583_0_0j1
  · exact n10583_0_0j2
  · exact n10583_0_0j3
  · exact n10583_0_0j4
  · exact n10583_0_0j5
  · exact n10583_0_0j6
  · exact n10583_0_0j7
  · exact n10583_0_0j8
  · exact n10583_0_0j9
  · exact n10583_0_0j10
private theorem n10584_0_0j0 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t0
private theorem n10584_0_0j1 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t1
private theorem n10584_0_0j2 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t2
private theorem n10584_0_0j3 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t3
private theorem n10584_0_0j5 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t5
private theorem n10584_0_0j6 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10584_0_0v (fun _ => activeSpan137) n10584_0_0t6
private theorem n10584_0_0j7 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t7
private theorem n10584_0_0j8 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t8
private theorem n10584_0_0j9 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10584_0_0v (by simp) n10584_0_0t9
private theorem n10584_0_0j4 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10584_valid endpointValue10585_valid endpointPass10584_4
private theorem n10584_0_0j10 : SpanFeatureComponent (atomOwner ⟨10584,by decide⟩) 137 (⟨3601433,5242880,by decide,by decide⟩ : ℚ) (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10584_valid endpointValue10585_valid endpointPass10584_10
theorem atomReplay10584 : Numerics.SpanFeatureBounds (atomOwner ⟨10584,by decide⟩) (atomSpan ⟨10584,by decide⟩) (atomLeft ⟨10584,by decide⟩) (atomRight ⟨10584,by decide⟩) := by
  have hs : atomSpan ⟨10584,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10584,by decide⟩ = (⟨3601433,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10584,by decide⟩ = (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10584_0_0j0
  · exact n10584_0_0j1
  · exact n10584_0_0j2
  · exact n10584_0_0j3
  · exact n10584_0_0j4
  · exact n10584_0_0j5
  · exact n10584_0_0j6
  · exact n10584_0_0j7
  · exact n10584_0_0j8
  · exact n10584_0_0j9
  · exact n10584_0_0j10
private theorem n10585_0_0j0 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t0
private theorem n10585_0_0j1 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t1
private theorem n10585_0_0j2 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t2
private theorem n10585_0_0j3 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t3
private theorem n10585_0_0j5 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t5
private theorem n10585_0_0j6 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10585_0_0v (fun _ => activeSpan137) n10585_0_0t6
private theorem n10585_0_0j7 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t7
private theorem n10585_0_0j8 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t8
private theorem n10585_0_0j9 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10585_0_0v (by simp) n10585_0_0t9
private theorem n10585_0_0j4 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10585_valid endpointValue10586_valid endpointPass10585_4
private theorem n10585_0_0j10 : SpanFeatureComponent (atomOwner ⟨10585,by decide⟩) 137 (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10585_valid endpointValue10586_valid endpointPass10585_10
theorem atomReplay10585 : Numerics.SpanFeatureBounds (atomOwner ⟨10585,by decide⟩) (atomSpan ⟨10585,by decide⟩) (atomLeft ⟨10585,by decide⟩) (atomRight ⟨10585,by decide⟩) := by
  have hs : atomSpan ⟨10585,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10585,by decide⟩ = (⟨31116812867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10585,by decide⟩ = (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10585_0_0j0
  · exact n10585_0_0j1
  · exact n10585_0_0j2
  · exact n10585_0_0j3
  · exact n10585_0_0j4
  · exact n10585_0_0j5
  · exact n10585_0_0j6
  · exact n10585_0_0j7
  · exact n10585_0_0j8
  · exact n10585_0_0j9
  · exact n10585_0_0j10
private theorem n10586_0_0j0 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t0
private theorem n10586_0_0j1 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t1
private theorem n10586_0_0j2 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t2
private theorem n10586_0_0j3 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t3
private theorem n10586_0_0j5 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t5
private theorem n10586_0_0j6 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10586_0_0v (fun _ => activeSpan137) n10586_0_0t6
private theorem n10586_0_0j7 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t7
private theorem n10586_0_0j8 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t8
private theorem n10586_0_0j9 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10586_0_0v (by simp) n10586_0_0t9
private theorem n10586_0_0j4 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10586_valid endpointValue10587_valid endpointPass10586_4
private theorem n10586_0_0j10 : SpanFeatureComponent (atomOwner ⟨10586,by decide⟩) 137 (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10586_valid endpointValue10587_valid endpointPass10586_10
theorem atomReplay10586 : Numerics.SpanFeatureBounds (atomOwner ⟨10586,by decide⟩) (atomSpan ⟨10586,by decide⟩) (atomLeft ⟨10586,by decide⟩) (atomRight ⟨10586,by decide⟩) := by
  have hs : atomSpan ⟨10586,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10586,by decide⟩ = (⟨3889655621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10586,by decide⟩ = (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10586_0_0j0
  · exact n10586_0_0j1
  · exact n10586_0_0j2
  · exact n10586_0_0j3
  · exact n10586_0_0j4
  · exact n10586_0_0j5
  · exact n10586_0_0j6
  · exact n10586_0_0j7
  · exact n10586_0_0j8
  · exact n10586_0_0j9
  · exact n10586_0_0j10
private theorem n10587_0_0j0 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t0
private theorem n10587_0_0j1 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t1
private theorem n10587_0_0j2 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t2
private theorem n10587_0_0j3 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t3
private theorem n10587_0_0j5 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t5
private theorem n10587_0_0j6 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10587_0_0v (fun _ => activeSpan137) n10587_0_0t6
private theorem n10587_0_0j7 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t7
private theorem n10587_0_0j8 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t8
private theorem n10587_0_0j9 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10587_0_0v (by simp) n10587_0_0t9
private theorem n10587_0_0j4 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10587_valid endpointValue10588_valid endpointPass10587_4
private theorem n10587_0_0j10 : SpanFeatureComponent (atomOwner ⟨10587,by decide⟩) 137 (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) (⟨60777559,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10587_valid endpointValue10588_valid endpointPass10587_10
theorem atomReplay10587 : Numerics.SpanFeatureBounds (atomOwner ⟨10587,by decide⟩) (atomSpan ⟨10587,by decide⟩) (atomLeft ⟨10587,by decide⟩) (atomRight ⟨10587,by decide⟩) := by
  have hs : atomSpan ⟨10587,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10587,by decide⟩ = (⟨1152506571,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10587,by decide⟩ = (⟨60777559,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10587_0_0j0
  · exact n10587_0_0j1
  · exact n10587_0_0j2
  · exact n10587_0_0j3
  · exact n10587_0_0j4
  · exact n10587_0_0j5
  · exact n10587_0_0j6
  · exact n10587_0_0j7
  · exact n10587_0_0j8
  · exact n10587_0_0j9
  · exact n10587_0_0j10
private theorem n10588_0_0j0 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t0
private theorem n10588_0_0j1 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t1
private theorem n10588_0_0j2 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t2
private theorem n10588_0_0j3 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t3
private theorem n10588_0_0j5 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t5
private theorem n10588_0_0j6 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10588_0_0v (fun _ => activeSpan137) n10588_0_0t6
private theorem n10588_0_0j7 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t7
private theorem n10588_0_0j8 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t8
private theorem n10588_0_0j9 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10588_0_0v (by simp) n10588_0_0t9
private theorem n10588_0_0j4 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10588_valid endpointValue10589_valid endpointPass10588_4
private theorem n10588_0_0j10 : SpanFeatureComponent (atomOwner ⟨10588,by decide⟩) 137 (⟨60777559,88473600,by decide,by decide⟩ : ℚ) (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10588_valid endpointValue10589_valid endpointPass10588_10
theorem atomReplay10588 : Numerics.SpanFeatureBounds (atomOwner ⟨10588,by decide⟩) (atomSpan ⟨10588,by decide⟩) (atomLeft ⟨10588,by decide⟩) (atomRight ⟨10588,by decide⟩) := by
  have hs : atomSpan ⟨10588,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10588,by decide⟩ = (⟨60777559,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10588,by decide⟩ = (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10588_0_0j0
  · exact n10588_0_0j1
  · exact n10588_0_0j2
  · exact n10588_0_0j3
  · exact n10588_0_0j4
  · exact n10588_0_0j5
  · exact n10588_0_0j6
  · exact n10588_0_0j7
  · exact n10588_0_0j8
  · exact n10588_0_0j9
  · exact n10588_0_0j10
private theorem n10589_0_0j0 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t0
private theorem n10589_0_0j1 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t1
private theorem n10589_0_0j2 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t2
private theorem n10589_0_0j3 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t3
private theorem n10589_0_0j5 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t5
private theorem n10589_0_0j6 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10589_0_0v (fun _ => activeSpan137) n10589_0_0t6
private theorem n10589_0_0j7 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t7
private theorem n10589_0_0j8 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t8
private theorem n10589_0_0j9 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10589_0_0v (by simp) n10589_0_0t9
private theorem n10589_0_0j4 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10589_valid endpointValue10590_valid endpointPass10589_4
private theorem n10589_0_0j10 : SpanFeatureComponent (atomOwner ⟨10589,by decide⟩) 137 (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) (⟨144069337,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10589_valid endpointValue10590_valid endpointPass10589_10
theorem atomReplay10589 : Numerics.SpanFeatureBounds (atomOwner ⟨10589,by decide⟩) (atomSpan ⟨10589,by decide⟩) (atomLeft ⟨10589,by decide⟩) (atomRight ⟨10589,by decide⟩) := by
  have hs : atomSpan ⟨10589,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10589,by decide⟩ = (⟨6223708667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10589,by decide⟩ = (⟨144069337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10589_0_0j0
  · exact n10589_0_0j1
  · exact n10589_0_0j2
  · exact n10589_0_0j3
  · exact n10589_0_0j4
  · exact n10589_0_0j5
  · exact n10589_0_0j6
  · exact n10589_0_0j7
  · exact n10589_0_0j8
  · exact n10589_0_0j9
  · exact n10589_0_0j10
private theorem n10590_0_0j0 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t0
private theorem n10590_0_0j1 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t1
private theorem n10590_0_0j2 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t2
private theorem n10590_0_0j3 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t3
private theorem n10590_0_0j5 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t5
private theorem n10590_0_0j6 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10590_0_0v (fun _ => activeSpan137) n10590_0_0t6
private theorem n10590_0_0j7 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t7
private theorem n10590_0_0j8 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t8
private theorem n10590_0_0j9 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10590_0_0v (by simp) n10590_0_0t9
private theorem n10590_0_0j4 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10590_valid endpointValue10591_valid endpointPass10590_4
private theorem n10590_0_0j10 : SpanFeatureComponent (atomOwner ⟨10590,by decide⟩) 137 (⟨144069337,209715200,by decide,by decide⟩ : ℚ) (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10590_valid endpointValue10591_valid endpointPass10590_10
theorem atomReplay10590 : Numerics.SpanFeatureBounds (atomOwner ⟨10590,by decide⟩) (atomSpan ⟨10590,by decide⟩) (atomLeft ⟨10590,by decide⟩) (atomRight ⟨10590,by decide⟩) := by
  have hs : atomSpan ⟨10590,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10590,by decide⟩ = (⟨144069337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10590,by decide⟩ = (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10590_0_0j0
  · exact n10590_0_0j1
  · exact n10590_0_0j2
  · exact n10590_0_0j3
  · exact n10590_0_0j4
  · exact n10590_0_0j5
  · exact n10590_0_0j6
  · exact n10590_0_0j7
  · exact n10590_0_0j8
  · exact n10590_0_0j9
  · exact n10590_0_0j10
private theorem n10591_0_0j0 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t0
private theorem n10591_0_0j1 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t1
private theorem n10591_0_0j2 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t2
private theorem n10591_0_0j3 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t3
private theorem n10591_0_0j5 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t5
private theorem n10591_0_0j6 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10591_0_0v (fun _ => activeSpan137) n10591_0_0t6
private theorem n10591_0_0j7 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t7
private theorem n10591_0_0j8 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t8
private theorem n10591_0_0j9 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10591_0_0v (by simp) n10591_0_0t9
private theorem n10591_0_0j4 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10591_valid endpointValue10592_valid endpointPass10591_4
private theorem n10591_0_0j10 : SpanFeatureComponent (atomOwner ⟨10591,by decide⟩) 137 (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) (⟨486247573,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10591_valid endpointValue10592_valid endpointPass10591_10
theorem atomReplay10591 : Numerics.SpanFeatureBounds (atomOwner ⟨10591,by decide⟩) (atomSpan ⟨10591,by decide⟩) (atomLeft ⟨10591,by decide⟩) (atomRight ⟨10591,by decide⟩) := by
  have hs : atomSpan ⟨10591,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10591,by decide⟩ = (⟨31119410573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10591,by decide⟩ = (⟨486247573,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10591_0_0j0
  · exact n10591_0_0j1
  · exact n10591_0_0j2
  · exact n10591_0_0j3
  · exact n10591_0_0j4
  · exact n10591_0_0j5
  · exact n10591_0_0j6
  · exact n10591_0_0j7
  · exact n10591_0_0j8
  · exact n10591_0_0j9
  · exact n10591_0_0j10

theorem replayPart330 : CoversIndices AtomReplayed 10560 10592 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10560 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10560
  · intro h
    exact atomReplay10561
  · intro h
    exact atomReplay10562
  · intro h
    exact atomReplay10563
  · intro h
    exact atomReplay10564
  · intro h
    exact atomReplay10565
  · intro h
    exact atomReplay10566
  · intro h
    exact atomReplay10567
  · intro h
    exact atomReplay10568
  · intro h
    exact atomReplay10569
  · intro h
    exact atomReplay10570
  · intro h
    exact atomReplay10571
  · intro h
    exact atomReplay10572
  · intro h
    exact atomReplay10573
  · intro h
    exact atomReplay10574
  · intro h
    exact atomReplay10575
  · intro h
    exact atomReplay10576
  · intro h
    exact atomReplay10577
  · intro h
    exact atomReplay10578
  · intro h
    exact atomReplay10579
  · intro h
    exact atomReplay10580
  · intro h
    exact atomReplay10581
  · intro h
    exact atomReplay10582
  · intro h
    exact atomReplay10583
  · intro h
    exact atomReplay10584
  · intro h
    exact atomReplay10585
  · intro h
    exact atomReplay10586
  · intro h
    exact atomReplay10587
  · intro h
    exact atomReplay10588
  · intro h
    exact atomReplay10589
  · intro h
    exact atomReplay10590
  · intro h
    exact atomReplay10591
end Frankl.CertificateFeature
