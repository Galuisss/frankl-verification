import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part001
import Frankl.CertificateActiveSets.Part000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n32_0_0j0 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t0
private theorem n32_0_0j1 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t1
private theorem n32_0_0j2 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t2
private theorem n32_0_0j3 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t3
private theorem n32_0_0j4 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t4
private theorem n32_0_0j5 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t5
private theorem n32_0_0j6 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n32_0_0v (fun _ => activeSpan0) n32_0_0t6
private theorem n32_0_0j7 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t7
private theorem n32_0_0j8 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t8
private theorem n32_0_0j9 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t9
private theorem n32_0_0j10 : SpanFeatureComponent (atomOwner ⟨32,by decide⟩) 0 (⟨45133,1677721600,by decide,by decide⟩ : ℚ) (⟨161551,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n32_0_0v (by simp) n32_0_0t10
theorem atomReplay32 : Numerics.SpanFeatureBounds (atomOwner ⟨32,by decide⟩) (atomSpan ⟨32,by decide⟩) (atomLeft ⟨32,by decide⟩) (atomRight ⟨32,by decide⟩) := by
  have hs : atomSpan ⟨32,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨32,by decide⟩ = (⟨45133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨32,by decide⟩ = (⟨161551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n32_0_0j0
  · exact n32_0_0j1
  · exact n32_0_0j2
  · exact n32_0_0j3
  · exact n32_0_0j4
  · exact n32_0_0j5
  · exact n32_0_0j6
  · exact n32_0_0j7
  · exact n32_0_0j8
  · exact n32_0_0j9
  · exact n32_0_0j10
private theorem n33_0_0j0 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t0
private theorem n33_0_0j1 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t1
private theorem n33_0_0j2 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t2
private theorem n33_0_0j3 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t3
private theorem n33_0_0j4 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t4
private theorem n33_0_0j5 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t5
private theorem n33_0_0j6 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n33_0_0v (fun _ => activeSpan0) n33_0_0t6
private theorem n33_0_0j7 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t7
private theorem n33_0_0j8 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t8
private theorem n33_0_0j9 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t9
private theorem n33_0_0j10 : SpanFeatureComponent (atomOwner ⟨33,by decide⟩) 0 (⟨161551,5662310400,by decide,by decide⟩ : ℚ) (⟨54733,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n33_0_0v (by simp) n33_0_0t10
theorem atomReplay33 : Numerics.SpanFeatureBounds (atomOwner ⟨33,by decide⟩) (atomSpan ⟨33,by decide⟩) (atomLeft ⟨33,by decide⟩) (atomRight ⟨33,by decide⟩) := by
  have hs : atomSpan ⟨33,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨33,by decide⟩ = (⟨161551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨33,by decide⟩ = (⟨54733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n33_0_0j0
  · exact n33_0_0j1
  · exact n33_0_0j2
  · exact n33_0_0j3
  · exact n33_0_0j4
  · exact n33_0_0j5
  · exact n33_0_0j6
  · exact n33_0_0j7
  · exact n33_0_0j8
  · exact n33_0_0j9
  · exact n33_0_0j10
private theorem n34_0_0j0 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t0
private theorem n34_0_0j1 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t1
private theorem n34_0_0j2 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t2
private theorem n34_0_0j3 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t3
private theorem n34_0_0j4 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t4
private theorem n34_0_0j5 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t5
private theorem n34_0_0j6 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n34_0_0v (fun _ => activeSpan0) n34_0_0t6
private theorem n34_0_0j7 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t7
private theorem n34_0_0j8 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t8
private theorem n34_0_0j9 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t9
private theorem n34_0_0j10 : SpanFeatureComponent (atomOwner ⟨34,by decide⟩) 0 (⟨54733,1811939328,by decide,by decide⟩ : ℚ) (⟨837,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n34_0_0v (by simp) n34_0_0t10
theorem atomReplay34 : Numerics.SpanFeatureBounds (atomOwner ⟨34,by decide⟩) (atomSpan ⟨34,by decide⟩) (atomLeft ⟨34,by decide⟩) (atomRight ⟨34,by decide⟩) := by
  have hs : atomSpan ⟨34,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨34,by decide⟩ = (⟨54733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨34,by decide⟩ = (⟨837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n34_0_0j0
  · exact n34_0_0j1
  · exact n34_0_0j2
  · exact n34_0_0j3
  · exact n34_0_0j4
  · exact n34_0_0j5
  · exact n34_0_0j6
  · exact n34_0_0j7
  · exact n34_0_0j8
  · exact n34_0_0j9
  · exact n34_0_0j10
private theorem n35_0_0j0 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t0
private theorem n35_0_0j1 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t1
private theorem n35_0_0j2 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t2
private theorem n35_0_0j3 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t3
private theorem n35_0_0j4 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t4
private theorem n35_0_0j5 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t5
private theorem n35_0_0j6 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n35_0_0v (fun _ => activeSpan0) n35_0_0t6
private theorem n35_0_0j7 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t7
private theorem n35_0_0j8 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t8
private theorem n35_0_0j9 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t9
private theorem n35_0_0j10 : SpanFeatureComponent (atomOwner ⟨35,by decide⟩) 0 (⟨837,26214400,by decide,by decide⟩ : ℚ) (⟨305287,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n35_0_0v (by simp) n35_0_0t10
theorem atomReplay35 : Numerics.SpanFeatureBounds (atomOwner ⟨35,by decide⟩) (atomSpan ⟨35,by decide⟩) (atomLeft ⟨35,by decide⟩) (atomRight ⟨35,by decide⟩) := by
  have hs : atomSpan ⟨35,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨35,by decide⟩ = (⟨837,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨35,by decide⟩ = (⟨305287,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n35_0_0j0
  · exact n35_0_0j1
  · exact n35_0_0j2
  · exact n35_0_0j3
  · exact n35_0_0j4
  · exact n35_0_0j5
  · exact n35_0_0j6
  · exact n35_0_0j7
  · exact n35_0_0j8
  · exact n35_0_0j9
  · exact n35_0_0j10
private theorem n36_0_0j0 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t0
private theorem n36_0_0j1 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t1
private theorem n36_0_0j2 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t2
private theorem n36_0_0j3 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t3
private theorem n36_0_0j4 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t4
private theorem n36_0_0j5 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t5
private theorem n36_0_0j6 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n36_0_0v (fun _ => activeSpan0) n36_0_0t6
private theorem n36_0_0j7 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t7
private theorem n36_0_0j8 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t8
private theorem n36_0_0j9 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t9
private theorem n36_0_0j10 : SpanFeatureComponent (atomOwner ⟨36,by decide⟩) 0 (⟨305287,9059696640,by decide,by decide⟩ : ℚ) (⟨201077,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n36_0_0v (by simp) n36_0_0t10
theorem atomReplay36 : Numerics.SpanFeatureBounds (atomOwner ⟨36,by decide⟩) (atomSpan ⟨36,by decide⟩) (atomLeft ⟨36,by decide⟩) (atomRight ⟨36,by decide⟩) := by
  have hs : atomSpan ⟨36,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨36,by decide⟩ = (⟨305287,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨36,by decide⟩ = (⟨201077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n36_0_0j0
  · exact n36_0_0j1
  · exact n36_0_0j2
  · exact n36_0_0j3
  · exact n36_0_0j4
  · exact n36_0_0j5
  · exact n36_0_0j6
  · exact n36_0_0j7
  · exact n36_0_0j8
  · exact n36_0_0j9
  · exact n36_0_0j10
private theorem n37_0_0j0 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t0
private theorem n37_0_0j1 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t1
private theorem n37_0_0j2 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t2
private theorem n37_0_0j3 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t3
private theorem n37_0_0j4 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t4
private theorem n37_0_0j5 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t5
private theorem n37_0_0j6 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n37_0_0v (fun _ => activeSpan0) n37_0_0t6
private theorem n37_0_0j7 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t7
private theorem n37_0_0j8 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t8
private theorem n37_0_0j9 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t9
private theorem n37_0_0j10 : SpanFeatureComponent (atomOwner ⟨37,by decide⟩) 0 (⟨201077,5662310400,by decide,by decide⟩ : ℚ) (⟨62699,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n37_0_0v (by simp) n37_0_0t10
theorem atomReplay37 : Numerics.SpanFeatureBounds (atomOwner ⟨37,by decide⟩) (atomSpan ⟨37,by decide⟩) (atomLeft ⟨37,by decide⟩) (atomRight ⟨37,by decide⟩) := by
  have hs : atomSpan ⟨37,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨37,by decide⟩ = (⟨201077,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨37,by decide⟩ = (⟨62699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n37_0_0j0
  · exact n37_0_0j1
  · exact n37_0_0j2
  · exact n37_0_0j3
  · exact n37_0_0j4
  · exact n37_0_0j5
  · exact n37_0_0j6
  · exact n37_0_0j7
  · exact n37_0_0j8
  · exact n37_0_0j9
  · exact n37_0_0j10
private theorem n38_0_0j0 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t0
private theorem n38_0_0j1 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t1
private theorem n38_0_0j2 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t2
private theorem n38_0_0j3 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t3
private theorem n38_0_0j4 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t4
private theorem n38_0_0j5 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t5
private theorem n38_0_0j6 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n38_0_0v (fun _ => activeSpan0) n38_0_0t6
private theorem n38_0_0j7 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t7
private theorem n38_0_0j8 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t8
private theorem n38_0_0j9 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t9
private theorem n38_0_0j10 : SpanFeatureComponent (atomOwner ⟨38,by decide⟩) 0 (⟨62699,1677721600,by decide,by decide⟩ : ℚ) (⟨139,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n38_0_0v (by simp) n38_0_0t10
theorem atomReplay38 : Numerics.SpanFeatureBounds (atomOwner ⟨38,by decide⟩) (atomSpan ⟨38,by decide⟩) (atomLeft ⟨38,by decide⟩) (atomRight ⟨38,by decide⟩) := by
  have hs : atomSpan ⟨38,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨38,by decide⟩ = (⟨62699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨38,by decide⟩ = (⟨139,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n38_0_0j0
  · exact n38_0_0j1
  · exact n38_0_0j2
  · exact n38_0_0j3
  · exact n38_0_0j4
  · exact n38_0_0j5
  · exact n38_0_0j6
  · exact n38_0_0j7
  · exact n38_0_0j8
  · exact n38_0_0j9
  · exact n38_0_0j10
private theorem n39_0_0j0 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t0
private theorem n39_0_0j1 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t1
private theorem n39_0_0j2 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t2
private theorem n39_0_0j3 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t3
private theorem n39_0_0j4 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t4
private theorem n39_0_0j5 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t5
private theorem n39_0_0j6 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n39_0_0v (fun _ => activeSpan0) n39_0_0t6
private theorem n39_0_0j7 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t7
private theorem n39_0_0j8 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t8
private theorem n39_0_0j9 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t9
private theorem n39_0_0j10 : SpanFeatureComponent (atomOwner ⟨39,by decide⟩) 0 (⟨139,3538944,by decide,by decide⟩ : ℚ) (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n39_0_0v (by simp) n39_0_0t10
theorem atomReplay39 : Numerics.SpanFeatureBounds (atomOwner ⟨39,by decide⟩) (atomSpan ⟨39,by decide⟩) (atomLeft ⟨39,by decide⟩) (atomRight ⟨39,by decide⟩) := by
  have hs : atomSpan ⟨39,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨39,by decide⟩ = (⟨139,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨39,by decide⟩ = (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n39_0_0j0
  · exact n39_0_0j1
  · exact n39_0_0j2
  · exact n39_0_0j3
  · exact n39_0_0j4
  · exact n39_0_0j5
  · exact n39_0_0j6
  · exact n39_0_0j7
  · exact n39_0_0j8
  · exact n39_0_0j9
  · exact n39_0_0j10
private theorem n40_0_0j0 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t0
private theorem n40_0_0j1 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t1
private theorem n40_0_0j2 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t2
private theorem n40_0_0j3 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t3
private theorem n40_0_0j4 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t4
private theorem n40_0_0j5 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t5
private theorem n40_0_0j6 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n40_0_0v (fun _ => activeSpan0) n40_0_0t6
private theorem n40_0_0j7 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t7
private theorem n40_0_0j8 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t8
private theorem n40_0_0j9 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t9
private theorem n40_0_0j10 : SpanFeatureComponent (atomOwner ⟨40,by decide⟩) 0 (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) (⟨1813,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n40_0_0v (by simp) n40_0_0t10
theorem atomReplay40 : Numerics.SpanFeatureBounds (atomOwner ⟨40,by decide⟩) (atomSpan ⟨40,by decide⟩) (atomLeft ⟨40,by decide⟩) (atomRight ⟨40,by decide⟩) := by
  have hs : atomSpan ⟨40,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨40,by decide⟩ = (⟨1867591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨40,by decide⟩ = (⟨1813,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n40_0_0j0
  · exact n40_0_0j1
  · exact n40_0_0j2
  · exact n40_0_0j3
  · exact n40_0_0j4
  · exact n40_0_0j5
  · exact n40_0_0j6
  · exact n40_0_0j7
  · exact n40_0_0j8
  · exact n40_0_0j9
  · exact n40_0_0j10
private theorem n41_0_0j0 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t0
private theorem n41_0_0j1 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t1
private theorem n41_0_0j2 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t2
private theorem n41_0_0j3 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t3
private theorem n41_0_0j4 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t4
private theorem n41_0_0j5 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t5
private theorem n41_0_0j6 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n41_0_0v (fun _ => activeSpan0) n41_0_0t6
private theorem n41_0_0j7 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t7
private theorem n41_0_0j8 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t8
private theorem n41_0_0j9 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t9
private theorem n41_0_0j10 : SpanFeatureComponent (atomOwner ⟨41,by decide⟩) 0 (⟨1813,41943040,by decide,by decide⟩ : ℚ) (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n41_0_0v (by simp) n41_0_0t10
theorem atomReplay41 : Numerics.SpanFeatureBounds (atomOwner ⟨41,by decide⟩) (atomSpan ⟨41,by decide⟩) (atomLeft ⟨41,by decide⟩) (atomRight ⟨41,by decide⟩) := by
  have hs : atomSpan ⟨41,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨41,by decide⟩ = (⟨1813,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨41,by decide⟩ = (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n41_0_0j0
  · exact n41_0_0j1
  · exact n41_0_0j2
  · exact n41_0_0j3
  · exact n41_0_0j4
  · exact n41_0_0j5
  · exact n41_0_0j6
  · exact n41_0_0j7
  · exact n41_0_0j8
  · exact n41_0_0j9
  · exact n41_0_0j10
private theorem n42_0_0j0 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t0
private theorem n42_0_0j1 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t1
private theorem n42_0_0j2 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t2
private theorem n42_0_0j3 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t3
private theorem n42_0_0j4 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t4
private theorem n42_0_0j5 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t5
private theorem n42_0_0j6 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n42_0_0v (fun _ => activeSpan0) n42_0_0t6
private theorem n42_0_0j7 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t7
private theorem n42_0_0j8 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t8
private theorem n42_0_0j9 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t9
private theorem n42_0_0j10 : SpanFeatureComponent (atomOwner ⟨42,by decide⟩) 0 (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) (⟨33517,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n42_0_0v (by simp) n42_0_0t10
theorem atomReplay42 : Numerics.SpanFeatureBounds (atomOwner ⟨42,by decide⟩) (atomSpan ⟨42,by decide⟩) (atomLeft ⟨42,by decide⟩) (atomRight ⟨42,by decide⟩) := by
  have hs : atomSpan ⟨42,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨42,by decide⟩ = (⟨2050541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨42,by decide⟩ = (⟨33517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n42_0_0j0
  · exact n42_0_0j1
  · exact n42_0_0j2
  · exact n42_0_0j3
  · exact n42_0_0j4
  · exact n42_0_0j5
  · exact n42_0_0j6
  · exact n42_0_0j7
  · exact n42_0_0j8
  · exact n42_0_0j9
  · exact n42_0_0j10
private theorem n43_0_0j0 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t0
private theorem n43_0_0j1 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t1
private theorem n43_0_0j2 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t2
private theorem n43_0_0j3 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t3
private theorem n43_0_0j4 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t4
private theorem n43_0_0j5 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t5
private theorem n43_0_0j6 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n43_0_0v (fun _ => activeSpan0) n43_0_0t6
private theorem n43_0_0j7 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t7
private theorem n43_0_0j8 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t8
private theorem n43_0_0j9 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t9
private theorem n43_0_0j10 : SpanFeatureComponent (atomOwner ⟨43,by decide⟩) 0 (⟨33517,707788800,by decide,by decide⟩ : ℚ) (⟨3321,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n43_0_0v (by simp) n43_0_0t10
theorem atomReplay43 : Numerics.SpanFeatureBounds (atomOwner ⟨43,by decide⟩) (atomSpan ⟨43,by decide⟩) (atomLeft ⟨43,by decide⟩) (atomRight ⟨43,by decide⟩) := by
  have hs : atomSpan ⟨43,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨43,by decide⟩ = (⟨33517,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨43,by decide⟩ = (⟨3321,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n43_0_0j0
  · exact n43_0_0j1
  · exact n43_0_0j2
  · exact n43_0_0j3
  · exact n43_0_0j4
  · exact n43_0_0j5
  · exact n43_0_0j6
  · exact n43_0_0j7
  · exact n43_0_0j8
  · exact n43_0_0j9
  · exact n43_0_0j10
private theorem n44_0_0j0 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t0
private theorem n44_0_0j1 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t1
private theorem n44_0_0j2 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t2
private theorem n44_0_0j3 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t3
private theorem n44_0_0j4 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t4
private theorem n44_0_0j5 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t5
private theorem n44_0_0j6 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n44_0_0v (fun _ => activeSpan0) n44_0_0t6
private theorem n44_0_0j7 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t7
private theorem n44_0_0j8 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t8
private theorem n44_0_0j9 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t9
private theorem n44_0_0j10 : SpanFeatureComponent (atomOwner ⟨44,by decide⟩) 0 (⟨3321,67108864,by decide,by decide⟩ : ℚ) (⟨292537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n44_0_0v (by simp) n44_0_0t10
theorem atomReplay44 : Numerics.SpanFeatureBounds (atomOwner ⟨44,by decide⟩) (atomSpan ⟨44,by decide⟩) (atomLeft ⟨44,by decide⟩) (atomRight ⟨44,by decide⟩) := by
  have hs : atomSpan ⟨44,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨44,by decide⟩ = (⟨3321,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨44,by decide⟩ = (⟨292537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n44_0_0j0
  · exact n44_0_0j1
  · exact n44_0_0j2
  · exact n44_0_0j3
  · exact n44_0_0j4
  · exact n44_0_0j5
  · exact n44_0_0j6
  · exact n44_0_0j7
  · exact n44_0_0j8
  · exact n44_0_0j9
  · exact n44_0_0j10
private theorem n45_0_0j0 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t0
private theorem n45_0_0j1 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t1
private theorem n45_0_0j2 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t2
private theorem n45_0_0j3 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t3
private theorem n45_0_0j4 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t4
private theorem n45_0_0j5 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t5
private theorem n45_0_0j6 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n45_0_0v (fun _ => activeSpan0) n45_0_0t6
private theorem n45_0_0j7 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t7
private theorem n45_0_0j8 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t8
private theorem n45_0_0j9 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t9
private theorem n45_0_0j10 : SpanFeatureComponent (atomOwner ⟨45,by decide⟩) 0 (⟨292537,5662310400,by decide,by decide⟩ : ℚ) (⟨488189,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n45_0_0v (by simp) n45_0_0t10
theorem atomReplay45 : Numerics.SpanFeatureBounds (atomOwner ⟨45,by decide⟩) (atomSpan ⟨45,by decide⟩) (atomLeft ⟨45,by decide⟩) (atomRight ⟨45,by decide⟩) := by
  have hs : atomSpan ⟨45,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨45,by decide⟩ = (⟨292537,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨45,by decide⟩ = (⟨488189,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n45_0_0j0
  · exact n45_0_0j1
  · exact n45_0_0j2
  · exact n45_0_0j3
  · exact n45_0_0j4
  · exact n45_0_0j5
  · exact n45_0_0j6
  · exact n45_0_0j7
  · exact n45_0_0j8
  · exact n45_0_0j9
  · exact n45_0_0j10
private theorem n46_0_0j0 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t0
private theorem n46_0_0j1 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t1
private theorem n46_0_0j2 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t2
private theorem n46_0_0j3 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t3
private theorem n46_0_0j4 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t4
private theorem n46_0_0j5 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t5
private theorem n46_0_0j6 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n46_0_0v (fun _ => activeSpan0) n46_0_0t6
private theorem n46_0_0j7 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t7
private theorem n46_0_0j8 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t8
private theorem n46_0_0j9 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t9
private theorem n46_0_0j10 : SpanFeatureComponent (atomOwner ⟨46,by decide⟩) 0 (⟨488189,9059696640,by decide,by decide⟩ : ℚ) (⟨23,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n46_0_0v (by simp) n46_0_0t10
theorem atomReplay46 : Numerics.SpanFeatureBounds (atomOwner ⟨46,by decide⟩) (atomSpan ⟨46,by decide⟩) (atomLeft ⟨46,by decide⟩) (atomRight ⟨46,by decide⟩) := by
  have hs : atomSpan ⟨46,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨46,by decide⟩ = (⟨488189,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨46,by decide⟩ = (⟨23,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n46_0_0j0
  · exact n46_0_0j1
  · exact n46_0_0j2
  · exact n46_0_0j3
  · exact n46_0_0j4
  · exact n46_0_0j5
  · exact n46_0_0j6
  · exact n46_0_0j7
  · exact n46_0_0j8
  · exact n46_0_0j9
  · exact n46_0_0j10
private theorem n47_0_0j0 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t0
private theorem n47_0_0j1 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t1
private theorem n47_0_0j2 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t2
private theorem n47_0_0j3 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t3
private theorem n47_0_0j4 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t4
private theorem n47_0_0j5 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t5
private theorem n47_0_0j6 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n47_0_0v (fun _ => activeSpan0) n47_0_0t6
private theorem n47_0_0j7 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t7
private theorem n47_0_0j8 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t8
private theorem n47_0_0j9 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t9
private theorem n47_0_0j10 : SpanFeatureComponent (atomOwner ⟨47,by decide⟩) 0 (⟨23,409600,by decide,by decide⟩ : ℚ) (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n47_0_0v (by simp) n47_0_0t10
theorem atomReplay47 : Numerics.SpanFeatureBounds (atomOwner ⟨47,by decide⟩) (atomSpan ⟨47,by decide⟩) (atomLeft ⟨47,by decide⟩) (atomRight ⟨47,by decide⟩) := by
  have hs : atomSpan ⟨47,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨47,by decide⟩ = (⟨23,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨47,by decide⟩ = (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n47_0_0j0
  · exact n47_0_0j1
  · exact n47_0_0j2
  · exact n47_0_0j3
  · exact n47_0_0j4
  · exact n47_0_0j5
  · exact n47_0_0j6
  · exact n47_0_0j7
  · exact n47_0_0j8
  · exact n47_0_0j9
  · exact n47_0_0j10
private theorem n48_0_0j0 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t0
private theorem n48_0_0j1 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t1
private theorem n48_0_0j2 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t2
private theorem n48_0_0j3 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t3
private theorem n48_0_0j4 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t4
private theorem n48_0_0j5 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t5
private theorem n48_0_0j6 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n48_0_0v (fun _ => activeSpan0) n48_0_0t6
private theorem n48_0_0j7 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t7
private theorem n48_0_0j8 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t8
private theorem n48_0_0j9 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t9
private theorem n48_0_0j10 : SpanFeatureComponent (atomOwner ⟨48,by decide⟩) 0 (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) (⟨13775,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n48_0_0v (by simp) n48_0_0t10
theorem atomReplay48 : Numerics.SpanFeatureBounds (atomOwner ⟨48,by decide⟩) (atomSpan ⟨48,by decide⟩) (atomLeft ⟨48,by decide⟩) (atomRight ⟨48,by decide⟩) := by
  have hs : atomSpan ⟨48,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨48,by decide⟩ = (⟨2648303,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨48,by decide⟩ = (⟨13775,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n48_0_0j0
  · exact n48_0_0j1
  · exact n48_0_0j2
  · exact n48_0_0j3
  · exact n48_0_0j4
  · exact n48_0_0j5
  · exact n48_0_0j6
  · exact n48_0_0j7
  · exact n48_0_0j8
  · exact n48_0_0j9
  · exact n48_0_0j10
private theorem n49_0_0j0 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t0
private theorem n49_0_0j1 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t1
private theorem n49_0_0j2 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t2
private theorem n49_0_0j3 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t3
private theorem n49_0_0j4 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t4
private theorem n49_0_0j5 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t5
private theorem n49_0_0j6 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n49_0_0v (fun _ => activeSpan0) n49_0_0t6
private theorem n49_0_0j7 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t7
private theorem n49_0_0j8 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t8
private theorem n49_0_0j9 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t9
private theorem n49_0_0j10 : SpanFeatureComponent (atomOwner ⟨49,by decide⟩) 0 (⟨13775,226492416,by decide,by decide⟩ : ℚ) (⟨106063,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n49_0_0v (by simp) n49_0_0t10
theorem atomReplay49 : Numerics.SpanFeatureBounds (atomOwner ⟨49,by decide⟩) (atomSpan ⟨49,by decide⟩) (atomLeft ⟨49,by decide⟩) (atomRight ⟨49,by decide⟩) := by
  have hs : atomSpan ⟨49,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨49,by decide⟩ = (⟨13775,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨49,by decide⟩ = (⟨106063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n49_0_0j0
  · exact n49_0_0j1
  · exact n49_0_0j2
  · exact n49_0_0j3
  · exact n49_0_0j4
  · exact n49_0_0j5
  · exact n49_0_0j6
  · exact n49_0_0j7
  · exact n49_0_0j8
  · exact n49_0_0j9
  · exact n49_0_0j10
private theorem n50_0_0j0 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t0
private theorem n50_0_0j1 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t1
private theorem n50_0_0j2 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t2
private theorem n50_0_0j3 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t3
private theorem n50_0_0j4 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t4
private theorem n50_0_0j5 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t5
private theorem n50_0_0j6 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n50_0_0v (fun _ => activeSpan0) n50_0_0t6
private theorem n50_0_0j7 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t7
private theorem n50_0_0j8 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t8
private theorem n50_0_0j9 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t9
private theorem n50_0_0j10 : SpanFeatureComponent (atomOwner ⟨50,by decide⟩) 0 (⟨106063,1677721600,by decide,by decide⟩ : ℚ) (⟨1859,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n50_0_0v (by simp) n50_0_0t10
theorem atomReplay50 : Numerics.SpanFeatureBounds (atomOwner ⟨50,by decide⟩) (atomSpan ⟨50,by decide⟩) (atomLeft ⟨50,by decide⟩) (atomRight ⟨50,by decide⟩) := by
  have hs : atomSpan ⟨50,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨50,by decide⟩ = (⟨106063,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨50,by decide⟩ = (⟨1859,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n50_0_0j0
  · exact n50_0_0j1
  · exact n50_0_0j2
  · exact n50_0_0j3
  · exact n50_0_0j4
  · exact n50_0_0j5
  · exact n50_0_0j6
  · exact n50_0_0j7
  · exact n50_0_0j8
  · exact n50_0_0j9
  · exact n50_0_0j10
private theorem n51_0_0j0 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t0
private theorem n51_0_0j1 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t1
private theorem n51_0_0j2 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t2
private theorem n51_0_0j3 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t3
private theorem n51_0_0j4 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t4
private theorem n51_0_0j5 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t5
private theorem n51_0_0j6 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n51_0_0v (fun _ => activeSpan0) n51_0_0t6
private theorem n51_0_0j7 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t7
private theorem n51_0_0j8 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t8
private theorem n51_0_0j9 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t9
private theorem n51_0_0j10 : SpanFeatureComponent (atomOwner ⟨51,by decide⟩) 0 (⟨1859,28311552,by decide,by decide⟩ : ℚ) (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n51_0_0v (by simp) n51_0_0t10
theorem atomReplay51 : Numerics.SpanFeatureBounds (atomOwner ⟨51,by decide⟩) (atomSpan ⟨51,by decide⟩) (atomLeft ⟨51,by decide⟩) (atomRight ⟨51,by decide⟩) := by
  have hs : atomSpan ⟨51,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨51,by decide⟩ = (⟨1859,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨51,by decide⟩ = (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n51_0_0j0
  · exact n51_0_0j1
  · exact n51_0_0j2
  · exact n51_0_0j3
  · exact n51_0_0j4
  · exact n51_0_0j5
  · exact n51_0_0j6
  · exact n51_0_0j7
  · exact n51_0_0j8
  · exact n51_0_0j9
  · exact n51_0_0j10
private theorem n52_0_0j0 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t0
private theorem n52_0_0j1 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t1
private theorem n52_0_0j2 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t2
private theorem n52_0_0j3 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t3
private theorem n52_0_0j4 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t4
private theorem n52_0_0j5 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t5
private theorem n52_0_0j6 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n52_0_0v (fun _ => activeSpan0) n52_0_0t6
private theorem n52_0_0j7 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t7
private theorem n52_0_0j8 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t8
private theorem n52_0_0j9 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t9
private theorem n52_0_0j10 : SpanFeatureComponent (atomOwner ⟨52,by decide⟩) 0 (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) (⟨14823,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n52_0_0v (by simp) n52_0_0t10
theorem atomReplay52 : Numerics.SpanFeatureBounds (atomOwner ⟨52,by decide⟩) (atomSpan ⟨52,by decide⟩) (atomLeft ⟨52,by decide⟩) (atomRight ⟨52,by decide⟩) := by
  have hs : atomSpan ⟨52,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨52,by decide⟩ = (⟨3087091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨52,by decide⟩ = (⟨14823,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n52_0_0j0
  · exact n52_0_0j1
  · exact n52_0_0j2
  · exact n52_0_0j3
  · exact n52_0_0j4
  · exact n52_0_0j5
  · exact n52_0_0j6
  · exact n52_0_0j7
  · exact n52_0_0j8
  · exact n52_0_0j9
  · exact n52_0_0j10
private theorem n53_0_0j0 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t0
private theorem n53_0_0j1 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t1
private theorem n53_0_0j2 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t2
private theorem n53_0_0j3 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t3
private theorem n53_0_0j4 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t4
private theorem n53_0_0j5 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t5
private theorem n53_0_0j6 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n53_0_0v (fun _ => activeSpan0) n53_0_0t6
private theorem n53_0_0j7 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t7
private theorem n53_0_0j8 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t8
private theorem n53_0_0j9 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t9
private theorem n53_0_0j10 : SpanFeatureComponent (atomOwner ⟨53,by decide⟩) 0 (⟨14823,209715200,by decide,by decide⟩ : ℚ) (⟨132737,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n53_0_0v (by simp) n53_0_0t10
theorem atomReplay53 : Numerics.SpanFeatureBounds (atomOwner ⟨53,by decide⟩) (atomSpan ⟨53,by decide⟩) (atomLeft ⟨53,by decide⟩) (atomRight ⟨53,by decide⟩) := by
  have hs : atomSpan ⟨53,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨53,by decide⟩ = (⟨14823,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨53,by decide⟩ = (⟨132737,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n53_0_0j0
  · exact n53_0_0j1
  · exact n53_0_0j2
  · exact n53_0_0j3
  · exact n53_0_0j4
  · exact n53_0_0j5
  · exact n53_0_0j6
  · exact n53_0_0j7
  · exact n53_0_0j8
  · exact n53_0_0j9
  · exact n53_0_0j10
private theorem n54_0_0j0 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t0
private theorem n54_0_0j1 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t1
private theorem n54_0_0j2 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t2
private theorem n54_0_0j3 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t3
private theorem n54_0_0j4 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t4
private theorem n54_0_0j5 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t5
private theorem n54_0_0j6 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n54_0_0v (fun _ => activeSpan0) n54_0_0t6
private theorem n54_0_0j7 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t7
private theorem n54_0_0j8 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t8
private theorem n54_0_0j9 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t9
private theorem n54_0_0j10 : SpanFeatureComponent (atomOwner ⟨54,by decide⟩) 0 (⟨132737,1811939328,by decide,by decide⟩ : ℚ) (⟨6713,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n54_0_0v (by simp) n54_0_0t10
theorem atomReplay54 : Numerics.SpanFeatureBounds (atomOwner ⟨54,by decide⟩) (atomSpan ⟨54,by decide⟩) (atomLeft ⟨54,by decide⟩) (atomRight ⟨54,by decide⟩) := by
  have hs : atomSpan ⟨54,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨54,by decide⟩ = (⟨132737,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨54,by decide⟩ = (⟨6713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n54_0_0j0
  · exact n54_0_0j1
  · exact n54_0_0j2
  · exact n54_0_0j3
  · exact n54_0_0j4
  · exact n54_0_0j5
  · exact n54_0_0j6
  · exact n54_0_0j7
  · exact n54_0_0j8
  · exact n54_0_0j9
  · exact n54_0_0j10
private theorem n55_0_0j0 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t0
private theorem n55_0_0j1 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t1
private theorem n55_0_0j2 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t2
private theorem n55_0_0j3 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t3
private theorem n55_0_0j4 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t4
private theorem n55_0_0j5 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t5
private theorem n55_0_0j6 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n55_0_0v (fun _ => activeSpan0) n55_0_0t6
private theorem n55_0_0j7 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t7
private theorem n55_0_0j8 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t8
private theorem n55_0_0j9 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t9
private theorem n55_0_0j10 : SpanFeatureComponent (atomOwner ⟨55,by decide⟩) 0 (⟨6713,88473600,by decide,by decide⟩ : ℚ) (⟨26353,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n55_0_0v (by simp) n55_0_0t10
theorem atomReplay55 : Numerics.SpanFeatureBounds (atomOwner ⟨55,by decide⟩) (atomSpan ⟨55,by decide⟩) (atomLeft ⟨55,by decide⟩) (atomRight ⟨55,by decide⟩) := by
  have hs : atomSpan ⟨55,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨55,by decide⟩ = (⟨6713,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨55,by decide⟩ = (⟨26353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n55_0_0j0
  · exact n55_0_0j1
  · exact n55_0_0j2
  · exact n55_0_0j3
  · exact n55_0_0j4
  · exact n55_0_0j5
  · exact n55_0_0j6
  · exact n55_0_0j7
  · exact n55_0_0j8
  · exact n55_0_0j9
  · exact n55_0_0j10
private theorem n56_0_0j0 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t0
private theorem n56_0_0j1 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t1
private theorem n56_0_0j2 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t2
private theorem n56_0_0j3 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t3
private theorem n56_0_0j4 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t4
private theorem n56_0_0j5 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t5
private theorem n56_0_0j6 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n56_0_0v (fun _ => activeSpan0) n56_0_0t6
private theorem n56_0_0j7 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t7
private theorem n56_0_0j8 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t8
private theorem n56_0_0j9 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t9
private theorem n56_0_0j10 : SpanFeatureComponent (atomOwner ⟨56,by decide⟩) 0 (⟨26353,335544320,by decide,by decide⟩ : ℚ) (⟨460027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n56_0_0v (by simp) n56_0_0t10
theorem atomReplay56 : Numerics.SpanFeatureBounds (atomOwner ⟨56,by decide⟩) (atomSpan ⟨56,by decide⟩) (atomLeft ⟨56,by decide⟩) (atomRight ⟨56,by decide⟩) := by
  have hs : atomSpan ⟨56,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨56,by decide⟩ = (⟨26353,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨56,by decide⟩ = (⟨460027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n56_0_0j0
  · exact n56_0_0j1
  · exact n56_0_0j2
  · exact n56_0_0j3
  · exact n56_0_0j4
  · exact n56_0_0j5
  · exact n56_0_0j6
  · exact n56_0_0j7
  · exact n56_0_0j8
  · exact n56_0_0j9
  · exact n56_0_0j10
private theorem n57_0_0j0 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t0
private theorem n57_0_0j1 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t1
private theorem n57_0_0j2 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t2
private theorem n57_0_0j3 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t3
private theorem n57_0_0j4 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t4
private theorem n57_0_0j5 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t5
private theorem n57_0_0j6 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n57_0_0v (fun _ => activeSpan0) n57_0_0t6
private theorem n57_0_0j7 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t7
private theorem n57_0_0j8 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t8
private theorem n57_0_0j9 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t9
private theorem n57_0_0j10 : SpanFeatureComponent (atomOwner ⟨57,by decide⟩) 0 (⟨460027,5662310400,by decide,by decide⟩ : ℚ) (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n57_0_0v (by simp) n57_0_0t10
theorem atomReplay57 : Numerics.SpanFeatureBounds (atomOwner ⟨57,by decide⟩) (atomSpan ⟨57,by decide⟩) (atomLeft ⟨57,by decide⟩) (atomRight ⟨57,by decide⟩) := by
  have hs : atomSpan ⟨57,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨57,by decide⟩ = (⟨460027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨57,by decide⟩ = (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n57_0_0j0
  · exact n57_0_0j1
  · exact n57_0_0j2
  · exact n57_0_0j3
  · exact n57_0_0j4
  · exact n57_0_0j5
  · exact n57_0_0j6
  · exact n57_0_0j7
  · exact n57_0_0j8
  · exact n57_0_0j9
  · exact n57_0_0j10
private theorem n58_0_0j0 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t0
private theorem n58_0_0j1 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t1
private theorem n58_0_0j2 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t2
private theorem n58_0_0j3 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t3
private theorem n58_0_0j4 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t4
private theorem n58_0_0j5 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t5
private theorem n58_0_0j6 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n58_0_0v (fun _ => activeSpan0) n58_0_0t6
private theorem n58_0_0j7 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t7
private theorem n58_0_0j8 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t8
private theorem n58_0_0j9 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t9
private theorem n58_0_0j10 : SpanFeatureComponent (atomOwner ⟨58,by decide⟩) 0 (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) (⟨91,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n58_0_0v (by simp) n58_0_0t10
theorem atomReplay58 : Numerics.SpanFeatureBounds (atomOwner ⟨58,by decide⟩) (atomSpan ⟨58,by decide⟩) (atomLeft ⟨58,by decide⟩) (atomRight ⟨58,by decide⟩) := by
  have hs : atomSpan ⟨58,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨58,by decide⟩ = (⟨3804733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨58,by decide⟩ = (⟨91,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n58_0_0j0
  · exact n58_0_0j1
  · exact n58_0_0j2
  · exact n58_0_0j3
  · exact n58_0_0j4
  · exact n58_0_0j5
  · exact n58_0_0j6
  · exact n58_0_0j7
  · exact n58_0_0j8
  · exact n58_0_0j9
  · exact n58_0_0j10
private theorem n59_0_0j0 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t0
private theorem n59_0_0j1 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t1
private theorem n59_0_0j2 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t2
private theorem n59_0_0j3 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t3
private theorem n59_0_0j4 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t4
private theorem n59_0_0j5 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t5
private theorem n59_0_0j6 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n59_0_0v (fun _ => activeSpan0) n59_0_0t6
private theorem n59_0_0j7 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t7
private theorem n59_0_0j8 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t8
private theorem n59_0_0j9 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t9
private theorem n59_0_0j10 : SpanFeatureComponent (atomOwner ⟨59,by decide⟩) 0 (⟨91,1048576,by decide,by decide⟩ : ℚ) (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n59_0_0v (by simp) n59_0_0t10
theorem atomReplay59 : Numerics.SpanFeatureBounds (atomOwner ⟨59,by decide⟩) (atomSpan ⟨59,by decide⟩) (atomLeft ⟨59,by decide⟩) (atomRight ⟨59,by decide⟩) := by
  have hs : atomSpan ⟨59,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨59,by decide⟩ = (⟨91,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨59,by decide⟩ = (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n59_0_0j0
  · exact n59_0_0j1
  · exact n59_0_0j2
  · exact n59_0_0j3
  · exact n59_0_0j4
  · exact n59_0_0j5
  · exact n59_0_0j6
  · exact n59_0_0j7
  · exact n59_0_0j8
  · exact n59_0_0j9
  · exact n59_0_0j10
private theorem n60_0_0j0 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t0
private theorem n60_0_0j1 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t1
private theorem n60_0_0j2 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t2
private theorem n60_0_0j3 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t3
private theorem n60_0_0j4 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t4
private theorem n60_0_0j5 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t5
private theorem n60_0_0j6 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n60_0_0v (fun _ => activeSpan0) n60_0_0t6
private theorem n60_0_0j7 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t7
private theorem n60_0_0j8 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t8
private theorem n60_0_0j9 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t9
private theorem n60_0_0j10 : SpanFeatureComponent (atomOwner ⟨60,by decide⟩) 0 (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) (⟨104749,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n60_0_0v (by simp) n60_0_0t10
theorem atomReplay60 : Numerics.SpanFeatureBounds (atomOwner ⟨60,by decide⟩) (atomSpan ⟨60,by decide⟩) (atomLeft ⟨60,by decide⟩) (atomRight ⟨60,by decide⟩) := by
  have hs : atomSpan ⟨60,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨60,by decide⟩ = (⟨4059611,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨60,by decide⟩ = (⟨104749,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n60_0_0j0
  · exact n60_0_0j1
  · exact n60_0_0j2
  · exact n60_0_0j3
  · exact n60_0_0j4
  · exact n60_0_0j5
  · exact n60_0_0j6
  · exact n60_0_0j7
  · exact n60_0_0j8
  · exact n60_0_0j9
  · exact n60_0_0j10
private theorem n61_0_0j0 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t0
private theorem n61_0_0j1 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t1
private theorem n61_0_0j2 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t2
private theorem n61_0_0j3 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t3
private theorem n61_0_0j4 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t4
private theorem n61_0_0j5 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t5
private theorem n61_0_0j6 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n61_0_0v (fun _ => activeSpan0) n61_0_0t6
private theorem n61_0_0j7 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t7
private theorem n61_0_0j8 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t8
private theorem n61_0_0j9 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t9
private theorem n61_0_0j10 : SpanFeatureComponent (atomOwner ⟨61,by decide⟩) 0 (⟨104749,1132462080,by decide,by decide⟩ : ℚ) (⟨160083,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n61_0_0v (by simp) n61_0_0t10
theorem atomReplay61 : Numerics.SpanFeatureBounds (atomOwner ⟨61,by decide⟩) (atomSpan ⟨61,by decide⟩) (atomLeft ⟨61,by decide⟩) (atomRight ⟨61,by decide⟩) := by
  have hs : atomSpan ⟨61,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨61,by decide⟩ = (⟨104749,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨61,by decide⟩ = (⟨160083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n61_0_0j0
  · exact n61_0_0j1
  · exact n61_0_0j2
  · exact n61_0_0j3
  · exact n61_0_0j4
  · exact n61_0_0j5
  · exact n61_0_0j6
  · exact n61_0_0j7
  · exact n61_0_0j8
  · exact n61_0_0j9
  · exact n61_0_0j10
private theorem n62_0_0j0 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t0
private theorem n62_0_0j1 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t1
private theorem n62_0_0j2 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t2
private theorem n62_0_0j3 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t3
private theorem n62_0_0j4 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t4
private theorem n62_0_0j5 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t5
private theorem n62_0_0j6 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n62_0_0v (fun _ => activeSpan0) n62_0_0t6
private theorem n62_0_0j7 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t7
private theorem n62_0_0j8 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t8
private theorem n62_0_0j9 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t9
private theorem n62_0_0j10 : SpanFeatureComponent (atomOwner ⟨62,by decide⟩) 0 (⟨160083,1677721600,by decide,by decide⟩ : ℚ) (⟨17,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n62_0_0v (by simp) n62_0_0t10
theorem atomReplay62 : Numerics.SpanFeatureBounds (atomOwner ⟨62,by decide⟩) (atomSpan ⟨62,by decide⟩) (atomLeft ⟨62,by decide⟩) (atomRight ⟨62,by decide⟩) := by
  have hs : atomSpan ⟨62,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨62,by decide⟩ = (⟨160083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨62,by decide⟩ = (⟨17,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n62_0_0j0
  · exact n62_0_0j1
  · exact n62_0_0j2
  · exact n62_0_0j3
  · exact n62_0_0j4
  · exact n62_0_0j5
  · exact n62_0_0j6
  · exact n62_0_0j7
  · exact n62_0_0j8
  · exact n62_0_0j9
  · exact n62_0_0j10
private theorem n63_0_0j0 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t0
private theorem n63_0_0j1 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t1
private theorem n63_0_0j2 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t2
private theorem n63_0_0j3 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t3
private theorem n63_0_0j4 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t4
private theorem n63_0_0j5 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t5
private theorem n63_0_0j6 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n63_0_0v (fun _ => activeSpan0) n63_0_0t6
private theorem n63_0_0j7 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t7
private theorem n63_0_0j8 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t8
private theorem n63_0_0j9 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t9
private theorem n63_0_0j10 : SpanFeatureComponent (atomOwner ⟨63,by decide⟩) 0 (⟨17,172800,by decide,by decide⟩ : ℚ) (⟨183703,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n63_0_0v (by simp) n63_0_0t10
theorem atomReplay63 : Numerics.SpanFeatureBounds (atomOwner ⟨63,by decide⟩) (atomSpan ⟨63,by decide⟩) (atomLeft ⟨63,by decide⟩) (atomRight ⟨63,by decide⟩) := by
  have hs : atomSpan ⟨63,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨63,by decide⟩ = (⟨17,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨63,by decide⟩ = (⟨183703,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n63_0_0j0
  · exact n63_0_0j1
  · exact n63_0_0j2
  · exact n63_0_0j3
  · exact n63_0_0j4
  · exact n63_0_0j5
  · exact n63_0_0j6
  · exact n63_0_0j7
  · exact n63_0_0j8
  · exact n63_0_0j9
  · exact n63_0_0j10

theorem replayPart1 : CoversIndices AtomReplayed 32 64 := by
  refine coversIndices_of_fin (P := AtomReplayed) 32 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay32
  · intro h
    exact atomReplay33
  · intro h
    exact atomReplay34
  · intro h
    exact atomReplay35
  · intro h
    exact atomReplay36
  · intro h
    exact atomReplay37
  · intro h
    exact atomReplay38
  · intro h
    exact atomReplay39
  · intro h
    exact atomReplay40
  · intro h
    exact atomReplay41
  · intro h
    exact atomReplay42
  · intro h
    exact atomReplay43
  · intro h
    exact atomReplay44
  · intro h
    exact atomReplay45
  · intro h
    exact atomReplay46
  · intro h
    exact atomReplay47
  · intro h
    exact atomReplay48
  · intro h
    exact atomReplay49
  · intro h
    exact atomReplay50
  · intro h
    exact atomReplay51
  · intro h
    exact atomReplay52
  · intro h
    exact atomReplay53
  · intro h
    exact atomReplay54
  · intro h
    exact atomReplay55
  · intro h
    exact atomReplay56
  · intro h
    exact atomReplay57
  · intro h
    exact atomReplay58
  · intro h
    exact atomReplay59
  · intro h
    exact atomReplay60
  · intro h
    exact atomReplay61
  · intro h
    exact atomReplay62
  · intro h
    exact atomReplay63
end Frankl.CertificateFeature
