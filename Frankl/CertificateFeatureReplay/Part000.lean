import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part000
import Frankl.CertificateActiveSets.Part000
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n0_0_0j0 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t0
private theorem n0_0_0j1 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t1
private theorem n0_0_0j2 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t2
private theorem n0_0_0j3 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t3
private theorem n0_0_0j4 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t4
private theorem n0_0_0j5 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t5
private theorem n0_0_0j6 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n0_0_0v (fun _ => activeSpan0) n0_0_0t6
private theorem n0_0_0j7 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t7
private theorem n0_0_0j8 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t8
private theorem n0_0_0j9 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t9
private theorem n0_0_0j10 : SpanFeatureComponent (atomOwner ⟨0,by decide⟩) 0 (⟨0,1,by decide,by decide⟩ : ℚ) (⟨23,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n0_0_0v (by simp) n0_0_0t10
theorem atomReplay0 : Numerics.SpanFeatureBounds (atomOwner ⟨0,by decide⟩) (atomSpan ⟨0,by decide⟩) (atomLeft ⟨0,by decide⟩) (atomRight ⟨0,by decide⟩) := by
  have hs : atomSpan ⟨0,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨0,by decide⟩ = (⟨0,1,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨0,by decide⟩ = (⟨23,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n0_0_0j0
  · exact n0_0_0j1
  · exact n0_0_0j2
  · exact n0_0_0j3
  · exact n0_0_0j4
  · exact n0_0_0j5
  · exact n0_0_0j6
  · exact n0_0_0j7
  · exact n0_0_0j8
  · exact n0_0_0j9
  · exact n0_0_0j10
private theorem n1_0_0j0 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t0
private theorem n1_0_0j1 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t1
private theorem n1_0_0j2 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t2
private theorem n1_0_0j3 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t3
private theorem n1_0_0j4 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t4
private theorem n1_0_0j5 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t5
private theorem n1_0_0j6 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n1_0_0v (fun _ => activeSpan0) n1_0_0t6
private theorem n1_0_0j7 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t7
private theorem n1_0_0j8 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t8
private theorem n1_0_0j9 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t9
private theorem n1_0_0j10 : SpanFeatureComponent (atomOwner ⟨1,by decide⟩) 0 (⟨23,226492416,by decide,by decide⟩ : ℚ) (⟨383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1_0_0v (by simp) n1_0_0t10
theorem atomReplay1 : Numerics.SpanFeatureBounds (atomOwner ⟨1,by decide⟩) (atomSpan ⟨1,by decide⟩) (atomLeft ⟨1,by decide⟩) (atomRight ⟨1,by decide⟩) := by
  have hs : atomSpan ⟨1,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨1,by decide⟩ = (⟨23,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1,by decide⟩ = (⟨383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1_0_0j0
  · exact n1_0_0j1
  · exact n1_0_0j2
  · exact n1_0_0j3
  · exact n1_0_0j4
  · exact n1_0_0j5
  · exact n1_0_0j6
  · exact n1_0_0j7
  · exact n1_0_0j8
  · exact n1_0_0j9
  · exact n1_0_0j10
private theorem n2_0_0j0 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t0
private theorem n2_0_0j1 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t1
private theorem n2_0_0j2 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t2
private theorem n2_0_0j3 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t3
private theorem n2_0_0j4 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t4
private theorem n2_0_0j5 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t5
private theorem n2_0_0j6 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n2_0_0v (fun _ => activeSpan0) n2_0_0t6
private theorem n2_0_0j7 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t7
private theorem n2_0_0j8 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t8
private theorem n2_0_0j9 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t9
private theorem n2_0_0j10 : SpanFeatureComponent (atomOwner ⟨2,by decide⟩) 0 (⟨383,1677721600,by decide,by decide⟩ : ℚ) (⟨287,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2_0_0v (by simp) n2_0_0t10
theorem atomReplay2 : Numerics.SpanFeatureBounds (atomOwner ⟨2,by decide⟩) (atomSpan ⟨2,by decide⟩) (atomLeft ⟨2,by decide⟩) (atomRight ⟨2,by decide⟩) := by
  have hs : atomSpan ⟨2,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨2,by decide⟩ = (⟨383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2,by decide⟩ = (⟨287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2_0_0j0
  · exact n2_0_0j1
  · exact n2_0_0j2
  · exact n2_0_0j3
  · exact n2_0_0j4
  · exact n2_0_0j5
  · exact n2_0_0j6
  · exact n2_0_0j7
  · exact n2_0_0j8
  · exact n2_0_0j9
  · exact n2_0_0j10
private theorem n3_0_0j0 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t0
private theorem n3_0_0j1 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t1
private theorem n3_0_0j2 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t2
private theorem n3_0_0j3 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t3
private theorem n3_0_0j4 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t4
private theorem n3_0_0j5 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t5
private theorem n3_0_0j6 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n3_0_0v (fun _ => activeSpan0) n3_0_0t6
private theorem n3_0_0j7 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t7
private theorem n3_0_0j8 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t8
private theorem n3_0_0j9 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t9
private theorem n3_0_0j10 : SpanFeatureComponent (atomOwner ⟨3,by decide⟩) 0 (⟨287,707788800,by decide,by decide⟩ : ℚ) (⟨1147,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3_0_0v (by simp) n3_0_0t10
theorem atomReplay3 : Numerics.SpanFeatureBounds (atomOwner ⟨3,by decide⟩) (atomSpan ⟨3,by decide⟩) (atomLeft ⟨3,by decide⟩) (atomRight ⟨3,by decide⟩) := by
  have hs : atomSpan ⟨3,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨3,by decide⟩ = (⟨287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3,by decide⟩ = (⟨1147,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3_0_0j0
  · exact n3_0_0j1
  · exact n3_0_0j2
  · exact n3_0_0j3
  · exact n3_0_0j4
  · exact n3_0_0j5
  · exact n3_0_0j6
  · exact n3_0_0j7
  · exact n3_0_0j8
  · exact n3_0_0j9
  · exact n3_0_0j10
private theorem n4_0_0j0 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t0
private theorem n4_0_0j1 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t1
private theorem n4_0_0j2 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t2
private theorem n4_0_0j3 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t3
private theorem n4_0_0j4 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t4
private theorem n4_0_0j5 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t5
private theorem n4_0_0j6 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n4_0_0v (fun _ => activeSpan0) n4_0_0t6
private theorem n4_0_0j7 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t7
private theorem n4_0_0j8 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t8
private theorem n4_0_0j9 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t9
private theorem n4_0_0j10 : SpanFeatureComponent (atomOwner ⟨4,by decide⟩) 0 (⟨1147,1811939328,by decide,by decide⟩ : ℚ) (⟨191,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4_0_0v (by simp) n4_0_0t10
theorem atomReplay4 : Numerics.SpanFeatureBounds (atomOwner ⟨4,by decide⟩) (atomSpan ⟨4,by decide⟩) (atomLeft ⟨4,by decide⟩) (atomRight ⟨4,by decide⟩) := by
  have hs : atomSpan ⟨4,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨4,by decide⟩ = (⟨1147,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4,by decide⟩ = (⟨191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4_0_0j0
  · exact n4_0_0j1
  · exact n4_0_0j2
  · exact n4_0_0j3
  · exact n4_0_0j4
  · exact n4_0_0j5
  · exact n4_0_0j6
  · exact n4_0_0j7
  · exact n4_0_0j8
  · exact n4_0_0j9
  · exact n4_0_0j10
private theorem n5_0_0j0 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t0
private theorem n5_0_0j1 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t1
private theorem n5_0_0j2 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t2
private theorem n5_0_0j3 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t3
private theorem n5_0_0j4 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t4
private theorem n5_0_0j5 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t5
private theorem n5_0_0j6 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n5_0_0v (fun _ => activeSpan0) n5_0_0t6
private theorem n5_0_0j7 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t7
private theorem n5_0_0j8 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t8
private theorem n5_0_0j9 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t9
private theorem n5_0_0j10 : SpanFeatureComponent (atomOwner ⟨5,by decide⟩) 0 (⟨191,209715200,by decide,by decide⟩ : ℚ) (⟨11221,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5_0_0v (by simp) n5_0_0t10
theorem atomReplay5 : Numerics.SpanFeatureBounds (atomOwner ⟨5,by decide⟩) (atomSpan ⟨5,by decide⟩) (atomLeft ⟨5,by decide⟩) (atomRight ⟨5,by decide⟩) := by
  have hs : atomSpan ⟨5,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨5,by decide⟩ = (⟨191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5,by decide⟩ = (⟨11221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5_0_0j0
  · exact n5_0_0j1
  · exact n5_0_0j2
  · exact n5_0_0j3
  · exact n5_0_0j4
  · exact n5_0_0j5
  · exact n5_0_0j6
  · exact n5_0_0j7
  · exact n5_0_0j8
  · exact n5_0_0j9
  · exact n5_0_0j10
private theorem n6_0_0j0 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t0
private theorem n6_0_0j1 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t1
private theorem n6_0_0j2 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t2
private theorem n6_0_0j3 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t3
private theorem n6_0_0j4 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t4
private theorem n6_0_0j5 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t5
private theorem n6_0_0j6 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n6_0_0v (fun _ => activeSpan0) n6_0_0t6
private theorem n6_0_0j7 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t7
private theorem n6_0_0j8 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t8
private theorem n6_0_0j9 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t9
private theorem n6_0_0j10 : SpanFeatureComponent (atomOwner ⟨6,by decide⟩) 0 (⟨11221,9059696640,by decide,by decide⟩ : ℚ) (⟨143,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6_0_0v (by simp) n6_0_0t10
theorem atomReplay6 : Numerics.SpanFeatureBounds (atomOwner ⟨6,by decide⟩) (atomSpan ⟨6,by decide⟩) (atomLeft ⟨6,by decide⟩) (atomRight ⟨6,by decide⟩) := by
  have hs : atomSpan ⟨6,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨6,by decide⟩ = (⟨11221,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6,by decide⟩ = (⟨143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6_0_0j0
  · exact n6_0_0j1
  · exact n6_0_0j2
  · exact n6_0_0j3
  · exact n6_0_0j4
  · exact n6_0_0j5
  · exact n6_0_0j6
  · exact n6_0_0j7
  · exact n6_0_0j8
  · exact n6_0_0j9
  · exact n6_0_0j10
private theorem n7_0_0j0 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t0
private theorem n7_0_0j1 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t1
private theorem n7_0_0j2 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t2
private theorem n7_0_0j3 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t3
private theorem n7_0_0j4 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t4
private theorem n7_0_0j5 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t5
private theorem n7_0_0j6 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n7_0_0v (fun _ => activeSpan0) n7_0_0t6
private theorem n7_0_0j7 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t7
private theorem n7_0_0j8 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t8
private theorem n7_0_0j9 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t9
private theorem n7_0_0j10 : SpanFeatureComponent (atomOwner ⟨7,by decide⟩) 0 (⟨143,88473600,by decide,by decide⟩ : ℚ) (⟨3429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7_0_0v (by simp) n7_0_0t10
theorem atomReplay7 : Numerics.SpanFeatureBounds (atomOwner ⟨7,by decide⟩) (atomSpan ⟨7,by decide⟩) (atomLeft ⟨7,by decide⟩) (atomRight ⟨7,by decide⟩) := by
  have hs : atomSpan ⟨7,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨7,by decide⟩ = (⟨143,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7,by decide⟩ = (⟨3429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7_0_0j0
  · exact n7_0_0j1
  · exact n7_0_0j2
  · exact n7_0_0j3
  · exact n7_0_0j4
  · exact n7_0_0j5
  · exact n7_0_0j6
  · exact n7_0_0j7
  · exact n7_0_0j8
  · exact n7_0_0j9
  · exact n7_0_0j10
private theorem n8_0_0j0 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t0
private theorem n8_0_0j1 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t1
private theorem n8_0_0j2 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t2
private theorem n8_0_0j3 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t3
private theorem n8_0_0j4 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t4
private theorem n8_0_0j5 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t5
private theorem n8_0_0j6 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n8_0_0v (fun _ => activeSpan0) n8_0_0t6
private theorem n8_0_0j7 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t7
private theorem n8_0_0j8 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t8
private theorem n8_0_0j9 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t9
private theorem n8_0_0j10 : SpanFeatureComponent (atomOwner ⟨8,by decide⟩) 0 (⟨3429,1677721600,by decide,by decide⟩ : ℚ) (⟨571,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8_0_0v (by simp) n8_0_0t10
theorem atomReplay8 : Numerics.SpanFeatureBounds (atomOwner ⟨8,by decide⟩) (atomSpan ⟨8,by decide⟩) (atomLeft ⟨8,by decide⟩) (atomRight ⟨8,by decide⟩) := by
  have hs : atomSpan ⟨8,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨8,by decide⟩ = (⟨3429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8,by decide⟩ = (⟨571,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8_0_0j0
  · exact n8_0_0j1
  · exact n8_0_0j2
  · exact n8_0_0j3
  · exact n8_0_0j4
  · exact n8_0_0j5
  · exact n8_0_0j6
  · exact n8_0_0j7
  · exact n8_0_0j8
  · exact n8_0_0j9
  · exact n8_0_0j10
private theorem n9_0_0j0 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t0
private theorem n9_0_0j1 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t1
private theorem n9_0_0j2 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t2
private theorem n9_0_0j3 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t3
private theorem n9_0_0j4 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t4
private theorem n9_0_0j5 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t5
private theorem n9_0_0j6 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n9_0_0v (fun _ => activeSpan0) n9_0_0t6
private theorem n9_0_0j7 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t7
private theorem n9_0_0j8 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t8
private theorem n9_0_0j9 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t9
private theorem n9_0_0j10 : SpanFeatureComponent (atomOwner ⟨9,by decide⟩) 0 (⟨571,226492416,by decide,by decide⟩ : ℚ) (⟨138061,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9_0_0v (by simp) n9_0_0t10
theorem atomReplay9 : Numerics.SpanFeatureBounds (atomOwner ⟨9,by decide⟩) (atomSpan ⟨9,by decide⟩) (atomLeft ⟨9,by decide⟩) (atomRight ⟨9,by decide⟩) := by
  have hs : atomSpan ⟨9,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨9,by decide⟩ = (⟨571,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9,by decide⟩ = (⟨138061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9_0_0j0
  · exact n9_0_0j1
  · exact n9_0_0j2
  · exact n9_0_0j3
  · exact n9_0_0j4
  · exact n9_0_0j5
  · exact n9_0_0j6
  · exact n9_0_0j7
  · exact n9_0_0j8
  · exact n9_0_0j9
  · exact n9_0_0j10
private theorem n10_0_0j0 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t0
private theorem n10_0_0j1 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t1
private theorem n10_0_0j2 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t2
private theorem n10_0_0j3 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t3
private theorem n10_0_0j4 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t4
private theorem n10_0_0j5 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t5
private theorem n10_0_0j6 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n10_0_0v (fun _ => activeSpan0) n10_0_0t6
private theorem n10_0_0j7 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t7
private theorem n10_0_0j8 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t8
private theorem n10_0_0j9 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t9
private theorem n10_0_0j10 : SpanFeatureComponent (atomOwner ⟨10,by decide⟩) 0 (⟨138061,45298483200,by decide,by decide⟩ : ℚ) (⟨19,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10_0_0v (by simp) n10_0_0t10
theorem atomReplay10 : Numerics.SpanFeatureBounds (atomOwner ⟨10,by decide⟩) (atomSpan ⟨10,by decide⟩) (atomLeft ⟨10,by decide⟩) (atomRight ⟨10,by decide⟩) := by
  have hs : atomSpan ⟨10,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨10,by decide⟩ = (⟨138061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10,by decide⟩ = (⟨19,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10_0_0j0
  · exact n10_0_0j1
  · exact n10_0_0j2
  · exact n10_0_0j3
  · exact n10_0_0j4
  · exact n10_0_0j5
  · exact n10_0_0j6
  · exact n10_0_0j7
  · exact n10_0_0j8
  · exact n10_0_0j9
  · exact n10_0_0j10
private theorem n11_0_0j0 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t0
private theorem n11_0_0j1 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t1
private theorem n11_0_0j2 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t2
private theorem n11_0_0j3 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t3
private theorem n11_0_0j4 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t4
private theorem n11_0_0j5 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t5
private theorem n11_0_0j6 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n11_0_0v (fun _ => activeSpan0) n11_0_0t6
private theorem n11_0_0j7 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t7
private theorem n11_0_0j8 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t8
private theorem n11_0_0j9 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t9
private theorem n11_0_0j10 : SpanFeatureComponent (atomOwner ⟨11,by decide⟩) 0 (⟨19,5242880,by decide,by decide⟩ : ℚ) (⟨192491,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11_0_0v (by simp) n11_0_0t10
theorem atomReplay11 : Numerics.SpanFeatureBounds (atomOwner ⟨11,by decide⟩) (atomSpan ⟨11,by decide⟩) (atomLeft ⟨11,by decide⟩) (atomRight ⟨11,by decide⟩) := by
  have hs : atomSpan ⟨11,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨11,by decide⟩ = (⟨19,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11,by decide⟩ = (⟨192491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11_0_0j0
  · exact n11_0_0j1
  · exact n11_0_0j2
  · exact n11_0_0j3
  · exact n11_0_0j4
  · exact n11_0_0j5
  · exact n11_0_0j6
  · exact n11_0_0j7
  · exact n11_0_0j8
  · exact n11_0_0j9
  · exact n11_0_0j10
private theorem n12_0_0j0 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t0
private theorem n12_0_0j1 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t1
private theorem n12_0_0j2 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t2
private theorem n12_0_0j3 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t3
private theorem n12_0_0j4 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t4
private theorem n12_0_0j5 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t5
private theorem n12_0_0j6 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n12_0_0v (fun _ => activeSpan0) n12_0_0t6
private theorem n12_0_0j7 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t7
private theorem n12_0_0j8 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t8
private theorem n12_0_0j9 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t9
private theorem n12_0_0j10 : SpanFeatureComponent (atomOwner ⟨12,by decide⟩) 0 (⟨192491,45298483200,by decide,by decide⟩ : ℚ) (⟨27881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n12_0_0v (by simp) n12_0_0t10
theorem atomReplay12 : Numerics.SpanFeatureBounds (atomOwner ⟨12,by decide⟩) (atomSpan ⟨12,by decide⟩) (atomLeft ⟨12,by decide⟩) (atomRight ⟨12,by decide⟩) := by
  have hs : atomSpan ⟨12,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨12,by decide⟩ = (⟨192491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨12,by decide⟩ = (⟨27881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n12_0_0j0
  · exact n12_0_0j1
  · exact n12_0_0j2
  · exact n12_0_0j3
  · exact n12_0_0j4
  · exact n12_0_0j5
  · exact n12_0_0j6
  · exact n12_0_0j7
  · exact n12_0_0j8
  · exact n12_0_0j9
  · exact n12_0_0j10
private theorem n13_0_0j0 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t0
private theorem n13_0_0j1 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t1
private theorem n13_0_0j2 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t2
private theorem n13_0_0j3 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t3
private theorem n13_0_0j4 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t4
private theorem n13_0_0j5 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t5
private theorem n13_0_0j6 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n13_0_0v (fun _ => activeSpan0) n13_0_0t6
private theorem n13_0_0j7 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t7
private theorem n13_0_0j8 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t8
private theorem n13_0_0j9 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t9
private theorem n13_0_0j10 : SpanFeatureComponent (atomOwner ⟨13,by decide⟩) 0 (⟨27881,5662310400,by decide,by decide⟩ : ℚ) (⟨379,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n13_0_0v (by simp) n13_0_0t10
theorem atomReplay13 : Numerics.SpanFeatureBounds (atomOwner ⟨13,by decide⟩) (atomSpan ⟨13,by decide⟩) (atomLeft ⟨13,by decide⟩) (atomRight ⟨13,by decide⟩) := by
  have hs : atomSpan ⟨13,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨13,by decide⟩ = (⟨27881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨13,by decide⟩ = (⟨379,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n13_0_0j0
  · exact n13_0_0j1
  · exact n13_0_0j2
  · exact n13_0_0j3
  · exact n13_0_0j4
  · exact n13_0_0j5
  · exact n13_0_0j6
  · exact n13_0_0j7
  · exact n13_0_0j8
  · exact n13_0_0j9
  · exact n13_0_0j10
private theorem n14_0_0j0 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t0
private theorem n14_0_0j1 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t1
private theorem n14_0_0j2 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t2
private theorem n14_0_0j3 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t3
private theorem n14_0_0j4 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t4
private theorem n14_0_0j5 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t5
private theorem n14_0_0j6 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n14_0_0v (fun _ => activeSpan0) n14_0_0t6
private theorem n14_0_0j7 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t7
private theorem n14_0_0j8 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t8
private theorem n14_0_0j9 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t9
private theorem n14_0_0j10 : SpanFeatureComponent (atomOwner ⟨14,by decide⟩) 0 (⟨379,67108864,by decide,by decide⟩ : ℚ) (⟨71,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n14_0_0v (by simp) n14_0_0t10
theorem atomReplay14 : Numerics.SpanFeatureBounds (atomOwner ⟨14,by decide⟩) (atomSpan ⟨14,by decide⟩) (atomLeft ⟨14,by decide⟩) (atomRight ⟨14,by decide⟩) := by
  have hs : atomSpan ⟨14,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨14,by decide⟩ = (⟨379,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨14,by decide⟩ = (⟨71,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n14_0_0j0
  · exact n14_0_0j1
  · exact n14_0_0j2
  · exact n14_0_0j3
  · exact n14_0_0j4
  · exact n14_0_0j5
  · exact n14_0_0j6
  · exact n14_0_0j7
  · exact n14_0_0j8
  · exact n14_0_0j9
  · exact n14_0_0j10
private theorem n15_0_0j0 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t0
private theorem n15_0_0j1 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t1
private theorem n15_0_0j2 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t2
private theorem n15_0_0j3 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t3
private theorem n15_0_0j4 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t4
private theorem n15_0_0j5 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t5
private theorem n15_0_0j6 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n15_0_0v (fun _ => activeSpan0) n15_0_0t6
private theorem n15_0_0j7 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t7
private theorem n15_0_0j8 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t8
private theorem n15_0_0j9 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t9
private theorem n15_0_0j10 : SpanFeatureComponent (atomOwner ⟨15,by decide⟩) 0 (⟨71,11059200,by decide,by decide⟩ : ℚ) (⟨65603,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n15_0_0v (by simp) n15_0_0t10
theorem atomReplay15 : Numerics.SpanFeatureBounds (atomOwner ⟨15,by decide⟩) (atomSpan ⟨15,by decide⟩) (atomLeft ⟨15,by decide⟩) (atomRight ⟨15,by decide⟩) := by
  have hs : atomSpan ⟨15,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨15,by decide⟩ = (⟨71,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨15,by decide⟩ = (⟨65603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n15_0_0j0
  · exact n15_0_0j1
  · exact n15_0_0j2
  · exact n15_0_0j3
  · exact n15_0_0j4
  · exact n15_0_0j5
  · exact n15_0_0j6
  · exact n15_0_0j7
  · exact n15_0_0j8
  · exact n15_0_0j9
  · exact n15_0_0j10
private theorem n16_0_0j0 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t0
private theorem n16_0_0j1 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t1
private theorem n16_0_0j2 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t2
private theorem n16_0_0j3 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t3
private theorem n16_0_0j4 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t4
private theorem n16_0_0j5 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t5
private theorem n16_0_0j6 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n16_0_0v (fun _ => activeSpan0) n16_0_0t6
private theorem n16_0_0j7 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t7
private theorem n16_0_0j8 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t8
private theorem n16_0_0j9 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t9
private theorem n16_0_0j10 : SpanFeatureComponent (atomOwner ⟨16,by decide⟩) 0 (⟨65603,9059696640,by decide,by decide⟩ : ℚ) (⟨1701,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n16_0_0v (by simp) n16_0_0t10
theorem atomReplay16 : Numerics.SpanFeatureBounds (atomOwner ⟨16,by decide⟩) (atomSpan ⟨16,by decide⟩) (atomLeft ⟨16,by decide⟩) (atomRight ⟨16,by decide⟩) := by
  have hs : atomSpan ⟨16,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨16,by decide⟩ = (⟨65603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨16,by decide⟩ = (⟨1701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n16_0_0j0
  · exact n16_0_0j1
  · exact n16_0_0j2
  · exact n16_0_0j3
  · exact n16_0_0j4
  · exact n16_0_0j5
  · exact n16_0_0j6
  · exact n16_0_0j7
  · exact n16_0_0j8
  · exact n16_0_0j9
  · exact n16_0_0j10
private theorem n17_0_0j0 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t0
private theorem n17_0_0j1 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t1
private theorem n17_0_0j2 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t2
private theorem n17_0_0j3 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t3
private theorem n17_0_0j4 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t4
private theorem n17_0_0j5 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t5
private theorem n17_0_0j6 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n17_0_0v (fun _ => activeSpan0) n17_0_0t6
private theorem n17_0_0j7 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t7
private theorem n17_0_0j8 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t8
private theorem n17_0_0j9 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t9
private theorem n17_0_0j10 : SpanFeatureComponent (atomOwner ⟨17,by decide⟩) 0 (⟨1701,209715200,by decide,by decide⟩ : ℚ) (⟨409013,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n17_0_0v (by simp) n17_0_0t10
theorem atomReplay17 : Numerics.SpanFeatureBounds (atomOwner ⟨17,by decide⟩) (atomSpan ⟨17,by decide⟩) (atomLeft ⟨17,by decide⟩) (atomRight ⟨17,by decide⟩) := by
  have hs : atomSpan ⟨17,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨17,by decide⟩ = (⟨1701,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨17,by decide⟩ = (⟨409013,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n17_0_0j0
  · exact n17_0_0j1
  · exact n17_0_0j2
  · exact n17_0_0j3
  · exact n17_0_0j4
  · exact n17_0_0j5
  · exact n17_0_0j6
  · exact n17_0_0j7
  · exact n17_0_0j8
  · exact n17_0_0j9
  · exact n17_0_0j10
private theorem n18_0_0j0 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t0
private theorem n18_0_0j1 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t1
private theorem n18_0_0j2 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t2
private theorem n18_0_0j3 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t3
private theorem n18_0_0j4 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t4
private theorem n18_0_0j5 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t5
private theorem n18_0_0j6 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n18_0_0v (fun _ => activeSpan0) n18_0_0t6
private theorem n18_0_0j7 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t7
private theorem n18_0_0j8 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t8
private theorem n18_0_0j9 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t9
private theorem n18_0_0j10 : SpanFeatureComponent (atomOwner ⟨18,by decide⟩) 0 (⟨409013,45298483200,by decide,by decide⟩ : ℚ) (⟨283,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n18_0_0v (by simp) n18_0_0t10
theorem atomReplay18 : Numerics.SpanFeatureBounds (atomOwner ⟨18,by decide⟩) (atomSpan ⟨18,by decide⟩) (atomLeft ⟨18,by decide⟩) (atomRight ⟨18,by decide⟩) := by
  have hs : atomSpan ⟨18,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨18,by decide⟩ = (⟨409013,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨18,by decide⟩ = (⟨283,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n18_0_0j0
  · exact n18_0_0j1
  · exact n18_0_0j2
  · exact n18_0_0j3
  · exact n18_0_0j4
  · exact n18_0_0j5
  · exact n18_0_0j6
  · exact n18_0_0j7
  · exact n18_0_0j8
  · exact n18_0_0j9
  · exact n18_0_0j10
private theorem n19_0_0j0 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t0
private theorem n19_0_0j1 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t1
private theorem n19_0_0j2 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t2
private theorem n19_0_0j3 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t3
private theorem n19_0_0j4 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t4
private theorem n19_0_0j5 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t5
private theorem n19_0_0j6 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n19_0_0v (fun _ => activeSpan0) n19_0_0t6
private theorem n19_0_0j7 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t7
private theorem n19_0_0j8 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t8
private theorem n19_0_0j9 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t9
private theorem n19_0_0j10 : SpanFeatureComponent (atomOwner ⟨19,by decide⟩) 0 (⟨283,28311552,by decide,by decide⟩ : ℚ) (⟨18473,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n19_0_0v (by simp) n19_0_0t10
theorem atomReplay19 : Numerics.SpanFeatureBounds (atomOwner ⟨19,by decide⟩) (atomSpan ⟨19,by decide⟩) (atomLeft ⟨19,by decide⟩) (atomRight ⟨19,by decide⟩) := by
  have hs : atomSpan ⟨19,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨19,by decide⟩ = (⟨283,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨19,by decide⟩ = (⟨18473,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n19_0_0j0
  · exact n19_0_0j1
  · exact n19_0_0j2
  · exact n19_0_0j3
  · exact n19_0_0j4
  · exact n19_0_0j5
  · exact n19_0_0j6
  · exact n19_0_0j7
  · exact n19_0_0j8
  · exact n19_0_0j9
  · exact n19_0_0j10
private theorem n20_0_0j0 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t0
private theorem n20_0_0j1 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t1
private theorem n20_0_0j2 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t2
private theorem n20_0_0j3 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t3
private theorem n20_0_0j4 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t4
private theorem n20_0_0j5 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t5
private theorem n20_0_0j6 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n20_0_0v (fun _ => activeSpan0) n20_0_0t6
private theorem n20_0_0j7 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t7
private theorem n20_0_0j8 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t8
private theorem n20_0_0j9 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t9
private theorem n20_0_0j10 : SpanFeatureComponent (atomOwner ⟨20,by decide⟩) 0 (⟨18473,1677721600,by decide,by decide⟩ : ℚ) (⟨13673,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n20_0_0v (by simp) n20_0_0t10
theorem atomReplay20 : Numerics.SpanFeatureBounds (atomOwner ⟨20,by decide⟩) (atomSpan ⟨20,by decide⟩) (atomLeft ⟨20,by decide⟩) (atomRight ⟨20,by decide⟩) := by
  have hs : atomSpan ⟨20,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨20,by decide⟩ = (⟨18473,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨20,by decide⟩ = (⟨13673,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n20_0_0j0
  · exact n20_0_0j1
  · exact n20_0_0j2
  · exact n20_0_0j3
  · exact n20_0_0j4
  · exact n20_0_0j5
  · exact n20_0_0j6
  · exact n20_0_0j7
  · exact n20_0_0j8
  · exact n20_0_0j9
  · exact n20_0_0j10
private theorem n21_0_0j0 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t0
private theorem n21_0_0j1 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t1
private theorem n21_0_0j2 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t2
private theorem n21_0_0j3 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t3
private theorem n21_0_0j4 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t4
private theorem n21_0_0j5 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t5
private theorem n21_0_0j6 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n21_0_0v (fun _ => activeSpan0) n21_0_0t6
private theorem n21_0_0j7 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t7
private theorem n21_0_0j8 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t8
private theorem n21_0_0j9 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t9
private theorem n21_0_0j10 : SpanFeatureComponent (atomOwner ⟨21,by decide⟩) 0 (⟨13673,1132462080,by decide,by decide⟩ : ℚ) (⟨597241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n21_0_0v (by simp) n21_0_0t10
theorem atomReplay21 : Numerics.SpanFeatureBounds (atomOwner ⟨21,by decide⟩) (atomSpan ⟨21,by decide⟩) (atomLeft ⟨21,by decide⟩) (atomRight ⟨21,by decide⟩) := by
  have hs : atomSpan ⟨21,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨21,by decide⟩ = (⟨13673,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨21,by decide⟩ = (⟨597241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n21_0_0j0
  · exact n21_0_0j1
  · exact n21_0_0j2
  · exact n21_0_0j3
  · exact n21_0_0j4
  · exact n21_0_0j5
  · exact n21_0_0j6
  · exact n21_0_0j7
  · exact n21_0_0j8
  · exact n21_0_0j9
  · exact n21_0_0j10
private theorem n22_0_0j0 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t0
private theorem n22_0_0j1 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t1
private theorem n22_0_0j2 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t2
private theorem n22_0_0j3 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t3
private theorem n22_0_0j4 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t4
private theorem n22_0_0j5 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t5
private theorem n22_0_0j6 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n22_0_0v (fun _ => activeSpan0) n22_0_0t6
private theorem n22_0_0j7 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t7
private theorem n22_0_0j8 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t8
private theorem n22_0_0j9 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t9
private theorem n22_0_0j10 : SpanFeatureComponent (atomOwner ⟨22,by decide⟩) 0 (⟨597241,45298483200,by decide,by decide⟩ : ℚ) (⟨47,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n22_0_0v (by simp) n22_0_0t10
theorem atomReplay22 : Numerics.SpanFeatureBounds (atomOwner ⟨22,by decide⟩) (atomSpan ⟨22,by decide⟩) (atomLeft ⟨22,by decide⟩) (atomRight ⟨22,by decide⟩) := by
  have hs : atomSpan ⟨22,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨22,by decide⟩ = (⟨597241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨22,by decide⟩ = (⟨47,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n22_0_0j0
  · exact n22_0_0j1
  · exact n22_0_0j2
  · exact n22_0_0j3
  · exact n22_0_0j4
  · exact n22_0_0j5
  · exact n22_0_0j6
  · exact n22_0_0j7
  · exact n22_0_0j8
  · exact n22_0_0j9
  · exact n22_0_0j10
private theorem n23_0_0j0 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t0
private theorem n23_0_0j1 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t1
private theorem n23_0_0j2 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t2
private theorem n23_0_0j3 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t3
private theorem n23_0_0j4 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t4
private theorem n23_0_0j5 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t5
private theorem n23_0_0j6 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n23_0_0v (fun _ => activeSpan0) n23_0_0t6
private theorem n23_0_0j7 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t7
private theorem n23_0_0j8 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t8
private theorem n23_0_0j9 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t9
private theorem n23_0_0j10 : SpanFeatureComponent (atomOwner ⟨23,by decide⟩) 0 (⟨47,3276800,by decide,by decide⟩ : ℚ) (⟨28175,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n23_0_0v (by simp) n23_0_0t10
theorem atomReplay23 : Numerics.SpanFeatureBounds (atomOwner ⟨23,by decide⟩) (atomSpan ⟨23,by decide⟩) (atomLeft ⟨23,by decide⟩) (atomRight ⟨23,by decide⟩) := by
  have hs : atomSpan ⟨23,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨23,by decide⟩ = (⟨47,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨23,by decide⟩ = (⟨28175,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n23_0_0j0
  · exact n23_0_0j1
  · exact n23_0_0j2
  · exact n23_0_0j3
  · exact n23_0_0j4
  · exact n23_0_0j5
  · exact n23_0_0j6
  · exact n23_0_0j7
  · exact n23_0_0j8
  · exact n23_0_0j9
  · exact n23_0_0j10
private theorem n24_0_0j0 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t0
private theorem n24_0_0j1 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t1
private theorem n24_0_0j2 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t2
private theorem n24_0_0j3 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t3
private theorem n24_0_0j4 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t4
private theorem n24_0_0j5 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t5
private theorem n24_0_0j6 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n24_0_0v (fun _ => activeSpan0) n24_0_0t6
private theorem n24_0_0j7 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t7
private theorem n24_0_0j8 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t8
private theorem n24_0_0j9 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t9
private theorem n24_0_0j10 : SpanFeatureComponent (atomOwner ⟨24,by decide⟩) 0 (⟨28175,1811939328,by decide,by decide⟩ : ℚ) (⟨95147,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n24_0_0v (by simp) n24_0_0t10
theorem atomReplay24 : Numerics.SpanFeatureBounds (atomOwner ⟨24,by decide⟩) (atomSpan ⟨24,by decide⟩) (atomLeft ⟨24,by decide⟩) (atomRight ⟨24,by decide⟩) := by
  have hs : atomSpan ⟨24,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨24,by decide⟩ = (⟨28175,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨24,by decide⟩ = (⟨95147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n24_0_0j0
  · exact n24_0_0j1
  · exact n24_0_0j2
  · exact n24_0_0j3
  · exact n24_0_0j4
  · exact n24_0_0j5
  · exact n24_0_0j6
  · exact n24_0_0j7
  · exact n24_0_0j8
  · exact n24_0_0j9
  · exact n24_0_0j10
private theorem n25_0_0j0 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t0
private theorem n25_0_0j1 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t1
private theorem n25_0_0j2 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t2
private theorem n25_0_0j3 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t3
private theorem n25_0_0j4 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t4
private theorem n25_0_0j5 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t5
private theorem n25_0_0j6 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n25_0_0v (fun _ => activeSpan0) n25_0_0t6
private theorem n25_0_0j7 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t7
private theorem n25_0_0j8 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t8
private theorem n25_0_0j9 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t9
private theorem n25_0_0j10 : SpanFeatureComponent (atomOwner ⟨25,by decide⟩) 0 (⟨95147,5662310400,by decide,by decide⟩ : ℚ) (⟨1215,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n25_0_0v (by simp) n25_0_0t10
theorem atomReplay25 : Numerics.SpanFeatureBounds (atomOwner ⟨25,by decide⟩) (atomSpan ⟨25,by decide⟩) (atomLeft ⟨25,by decide⟩) (atomRight ⟨25,by decide⟩) := by
  have hs : atomSpan ⟨25,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨25,by decide⟩ = (⟨95147,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨25,by decide⟩ = (⟨1215,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n25_0_0j0
  · exact n25_0_0j1
  · exact n25_0_0j2
  · exact n25_0_0j3
  · exact n25_0_0j4
  · exact n25_0_0j5
  · exact n25_0_0j6
  · exact n25_0_0j7
  · exact n25_0_0j8
  · exact n25_0_0j9
  · exact n25_0_0j10
private theorem n26_0_0j0 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t0
private theorem n26_0_0j1 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t1
private theorem n26_0_0j2 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t2
private theorem n26_0_0j3 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t3
private theorem n26_0_0j4 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t4
private theorem n26_0_0j5 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t5
private theorem n26_0_0j6 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n26_0_0v (fun _ => activeSpan0) n26_0_0t6
private theorem n26_0_0j7 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t7
private theorem n26_0_0j8 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t8
private theorem n26_0_0j9 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t9
private theorem n26_0_0j10 : SpanFeatureComponent (atomOwner ⟨26,by decide⟩) 0 (⟨1215,67108864,by decide,by decide⟩ : ℚ) (⟨13769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n26_0_0v (by simp) n26_0_0t10
theorem atomReplay26 : Numerics.SpanFeatureBounds (atomOwner ⟨26,by decide⟩) (atomSpan ⟨26,by decide⟩) (atomLeft ⟨26,by decide⟩) (atomRight ⟨26,by decide⟩) := by
  have hs : atomSpan ⟨26,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨26,by decide⟩ = (⟨1215,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨26,by decide⟩ = (⟨13769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n26_0_0j0
  · exact n26_0_0j1
  · exact n26_0_0j2
  · exact n26_0_0j3
  · exact n26_0_0j4
  · exact n26_0_0j5
  · exact n26_0_0j6
  · exact n26_0_0j7
  · exact n26_0_0j8
  · exact n26_0_0j9
  · exact n26_0_0j10
private theorem n27_0_0j0 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t0
private theorem n27_0_0j1 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t1
private theorem n27_0_0j2 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t2
private theorem n27_0_0j3 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t3
private theorem n27_0_0j4 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t4
private theorem n27_0_0j5 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t5
private theorem n27_0_0j6 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n27_0_0v (fun _ => activeSpan0) n27_0_0t6
private theorem n27_0_0j7 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t7
private theorem n27_0_0j8 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t8
private theorem n27_0_0j9 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t9
private theorem n27_0_0j10 : SpanFeatureComponent (atomOwner ⟨27,by decide⟩) 0 (⟨13769,707788800,by decide,by decide⟩ : ℚ) (⟨944443,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n27_0_0v (by simp) n27_0_0t10
theorem atomReplay27 : Numerics.SpanFeatureBounds (atomOwner ⟨27,by decide⟩) (atomSpan ⟨27,by decide⟩) (atomLeft ⟨27,by decide⟩) (atomRight ⟨27,by decide⟩) := by
  have hs : atomSpan ⟨27,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨27,by decide⟩ = (⟨13769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨27,by decide⟩ = (⟨944443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n27_0_0j0
  · exact n27_0_0j1
  · exact n27_0_0j2
  · exact n27_0_0j3
  · exact n27_0_0j4
  · exact n27_0_0j5
  · exact n27_0_0j6
  · exact n27_0_0j7
  · exact n27_0_0j8
  · exact n27_0_0j9
  · exact n27_0_0j10
private theorem n28_0_0j0 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t0
private theorem n28_0_0j1 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t1
private theorem n28_0_0j2 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t2
private theorem n28_0_0j3 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t3
private theorem n28_0_0j4 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t4
private theorem n28_0_0j5 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t5
private theorem n28_0_0j6 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n28_0_0v (fun _ => activeSpan0) n28_0_0t6
private theorem n28_0_0j7 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t7
private theorem n28_0_0j8 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t8
private theorem n28_0_0j9 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t9
private theorem n28_0_0j10 : SpanFeatureComponent (atomOwner ⟨28,by decide⟩) 0 (⟨944443,45298483200,by decide,by decide⟩ : ℚ) (⟨187,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n28_0_0v (by simp) n28_0_0t10
theorem atomReplay28 : Numerics.SpanFeatureBounds (atomOwner ⟨28,by decide⟩) (atomSpan ⟨28,by decide⟩) (atomLeft ⟨28,by decide⟩) (atomRight ⟨28,by decide⟩) := by
  have hs : atomSpan ⟨28,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨28,by decide⟩ = (⟨944443,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨28,by decide⟩ = (⟨187,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n28_0_0j0
  · exact n28_0_0j1
  · exact n28_0_0j2
  · exact n28_0_0j3
  · exact n28_0_0j4
  · exact n28_0_0j5
  · exact n28_0_0j6
  · exact n28_0_0j7
  · exact n28_0_0j8
  · exact n28_0_0j9
  · exact n28_0_0j10
private theorem n29_0_0j0 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t0
private theorem n29_0_0j1 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t1
private theorem n29_0_0j2 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t2
private theorem n29_0_0j3 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t3
private theorem n29_0_0j4 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t4
private theorem n29_0_0j5 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t5
private theorem n29_0_0j6 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n29_0_0v (fun _ => activeSpan0) n29_0_0t6
private theorem n29_0_0j7 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t7
private theorem n29_0_0j8 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t8
private theorem n29_0_0j9 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t9
private theorem n29_0_0j10 : SpanFeatureComponent (atomOwner ⟨29,by decide⟩) 0 (⟨187,8388608,by decide,by decide⟩ : ℚ) (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n29_0_0v (by simp) n29_0_0t10
theorem atomReplay29 : Numerics.SpanFeatureBounds (atomOwner ⟨29,by decide⟩) (atomSpan ⟨29,by decide⟩) (atomLeft ⟨29,by decide⟩) (atomRight ⟨29,by decide⟩) := by
  have hs : atomSpan ⟨29,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨29,by decide⟩ = (⟨187,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨29,by decide⟩ = (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n29_0_0j0
  · exact n29_0_0j1
  · exact n29_0_0j2
  · exact n29_0_0j3
  · exact n29_0_0j4
  · exact n29_0_0j5
  · exact n29_0_0j6
  · exact n29_0_0j7
  · exact n29_0_0j8
  · exact n29_0_0j9
  · exact n29_0_0j10
private theorem n30_0_0j0 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t0
private theorem n30_0_0j1 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t1
private theorem n30_0_0j2 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t2
private theorem n30_0_0j3 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t3
private theorem n30_0_0j4 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t4
private theorem n30_0_0j5 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t5
private theorem n30_0_0j6 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n30_0_0v (fun _ => activeSpan0) n30_0_0t6
private theorem n30_0_0j7 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t7
private theorem n30_0_0j8 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t8
private theorem n30_0_0j9 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t9
private theorem n30_0_0j10 : SpanFeatureComponent (atomOwner ⟨30,by decide⟩) 0 (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) (⟨7,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n30_0_0v (by simp) n30_0_0t10
theorem atomReplay30 : Numerics.SpanFeatureBounds (atomOwner ⟨30,by decide⟩) (atomSpan ⟨30,by decide⟩) (atomLeft ⟨30,by decide⟩) (atomRight ⟨30,by decide⟩) := by
  have hs : atomSpan ⟨30,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨30,by decide⟩ = (⟨1077281,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨30,by decide⟩ = (⟨7,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n30_0_0j0
  · exact n30_0_0j1
  · exact n30_0_0j2
  · exact n30_0_0j3
  · exact n30_0_0j4
  · exact n30_0_0j5
  · exact n30_0_0j6
  · exact n30_0_0j7
  · exact n30_0_0j8
  · exact n30_0_0j9
  · exact n30_0_0j10
private theorem n31_0_0j0 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t0
private theorem n31_0_0j1 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t1
private theorem n31_0_0j2 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t2
private theorem n31_0_0j3 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t3
private theorem n31_0_0j4 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t4
private theorem n31_0_0j5 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t5
private theorem n31_0_0j6 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n31_0_0v (fun _ => activeSpan0) n31_0_0t6
private theorem n31_0_0j7 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t7
private theorem n31_0_0j8 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t8
private theorem n31_0_0j9 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t9
private theorem n31_0_0j10 : SpanFeatureComponent (atomOwner ⟨31,by decide⟩) 0 (⟨7,276480,by decide,by decide⟩ : ℚ) (⟨45133,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n31_0_0v (by simp) n31_0_0t10
theorem atomReplay31 : Numerics.SpanFeatureBounds (atomOwner ⟨31,by decide⟩) (atomSpan ⟨31,by decide⟩) (atomLeft ⟨31,by decide⟩) (atomRight ⟨31,by decide⟩) := by
  have hs : atomSpan ⟨31,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨31,by decide⟩ = (⟨7,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨31,by decide⟩ = (⟨45133,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n31_0_0j0
  · exact n31_0_0j1
  · exact n31_0_0j2
  · exact n31_0_0j3
  · exact n31_0_0j4
  · exact n31_0_0j5
  · exact n31_0_0j6
  · exact n31_0_0j7
  · exact n31_0_0j8
  · exact n31_0_0j9
  · exact n31_0_0j10

theorem replayPart0 : CoversIndices AtomReplayed 0 32 := by
  refine coversIndices_of_fin (P := AtomReplayed) 0 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay0
  · intro h
    exact atomReplay1
  · intro h
    exact atomReplay2
  · intro h
    exact atomReplay3
  · intro h
    exact atomReplay4
  · intro h
    exact atomReplay5
  · intro h
    exact atomReplay6
  · intro h
    exact atomReplay7
  · intro h
    exact atomReplay8
  · intro h
    exact atomReplay9
  · intro h
    exact atomReplay10
  · intro h
    exact atomReplay11
  · intro h
    exact atomReplay12
  · intro h
    exact atomReplay13
  · intro h
    exact atomReplay14
  · intro h
    exact atomReplay15
  · intro h
    exact atomReplay16
  · intro h
    exact atomReplay17
  · intro h
    exact atomReplay18
  · intro h
    exact atomReplay19
  · intro h
    exact atomReplay20
  · intro h
    exact atomReplay21
  · intro h
    exact atomReplay22
  · intro h
    exact atomReplay23
  · intro h
    exact atomReplay24
  · intro h
    exact atomReplay25
  · intro h
    exact atomReplay26
  · intro h
    exact atomReplay27
  · intro h
    exact atomReplay28
  · intro h
    exact atomReplay29
  · intro h
    exact atomReplay30
  · intro h
    exact atomReplay31
end Frankl.CertificateFeature
