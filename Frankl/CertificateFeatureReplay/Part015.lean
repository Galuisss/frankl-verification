import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part015
import Frankl.CertificateFeatureReplay.Part013
import Frankl.CertificateActiveSets.Part000
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part000
import Frankl.CertificateDerivativeRegions.Part001
import Frankl.CertificateDerivativeRegions.Part028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n480_0_0j0 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t0
private theorem n480_0_0j1 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t1
private theorem n480_0_0j2 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t2
private theorem n480_0_0j3 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t3
private theorem n480_0_0j5 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t5
private theorem n480_0_0j6 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n480_0_0v (fun _ => activeSpan0) n480_0_0t6
private theorem n480_0_0j7 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t7
private theorem n480_0_0j8 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t8
private theorem n480_0_0j9 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n480_0_0v (by simp) n480_0_0t9
private theorem n480_0_0j4 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue480_valid endpointValue481_valid endpointPass480_4
private theorem n480_0_0j10 : SpanFeatureComponent (atomOwner ⟨480,by decide⟩) 0 (⟨6137,1382400,by decide,by decide⟩ : ℚ) (⟨23409,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue480_valid endpointValue481_valid endpointPass480_10
theorem atomReplay480 : Numerics.SpanFeatureBounds (atomOwner ⟨480,by decide⟩) (atomSpan ⟨480,by decide⟩) (atomLeft ⟨480,by decide⟩) (atomRight ⟨480,by decide⟩) := by
  have hs : atomSpan ⟨480,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨480,by decide⟩ = (⟨6137,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨480,by decide⟩ = (⟨23409,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n480_0_0j0
  · exact n480_0_0j1
  · exact n480_0_0j2
  · exact n480_0_0j3
  · exact n480_0_0j4
  · exact n480_0_0j5
  · exact n480_0_0j6
  · exact n480_0_0j7
  · exact n480_0_0j8
  · exact n480_0_0j9
  · exact n480_0_0j10
private theorem n481_0_0j0 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t0
private theorem n481_0_0j1 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t1
private theorem n481_0_0j2 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t2
private theorem n481_0_0j3 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t3
private theorem n481_0_0j5 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t5
private theorem n481_0_0j6 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n481_0_0v (fun _ => activeSpan0) n481_0_0t6
private theorem n481_0_0j7 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t7
private theorem n481_0_0j8 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t8
private theorem n481_0_0j9 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n481_0_0v (by simp) n481_0_0t9
private theorem n481_0_0j4 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue481_valid endpointValue482_valid endpointPass481_4
private theorem n481_0_0j10 : SpanFeatureComponent (atomOwner ⟨481,by decide⟩) 0 (⟨23409,5242880,by decide,by decide⟩ : ℚ) (⟨397243,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue481_valid endpointValue482_valid endpointPass481_10
theorem atomReplay481 : Numerics.SpanFeatureBounds (atomOwner ⟨481,by decide⟩) (atomSpan ⟨481,by decide⟩) (atomLeft ⟨481,by decide⟩) (atomRight ⟨481,by decide⟩) := by
  have hs : atomSpan ⟨481,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨481,by decide⟩ = (⟨23409,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨481,by decide⟩ = (⟨397243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n481_0_0j0
  · exact n481_0_0j1
  · exact n481_0_0j2
  · exact n481_0_0j3
  · exact n481_0_0j4
  · exact n481_0_0j5
  · exact n481_0_0j6
  · exact n481_0_0j7
  · exact n481_0_0j8
  · exact n481_0_0j9
  · exact n481_0_0j10
private theorem n482_0_0j0 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t0
private theorem n482_0_0j1 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t1
private theorem n482_0_0j2 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t2
private theorem n482_0_0j3 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t3
private theorem n482_0_0j5 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t5
private theorem n482_0_0j6 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n482_0_0v (fun _ => activeSpan0) n482_0_0t6
private theorem n482_0_0j7 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t7
private theorem n482_0_0j8 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t8
private theorem n482_0_0j9 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n482_0_0v (by simp) n482_0_0t9
private theorem n482_0_0j4 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue482_valid endpointValue483_valid endpointPass482_4
private theorem n482_0_0j10 : SpanFeatureComponent (atomOwner ⟨482,by decide⟩) 0 (⟨397243,88473600,by decide,by decide⟩ : ℚ) (⟨127813,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue482_valid endpointValue483_valid endpointPass482_10
theorem atomReplay482 : Numerics.SpanFeatureBounds (atomOwner ⟨482,by decide⟩) (atomSpan ⟨482,by decide⟩) (atomLeft ⟨482,by decide⟩) (atomRight ⟨482,by decide⟩) := by
  have hs : atomSpan ⟨482,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨482,by decide⟩ = (⟨397243,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨482,by decide⟩ = (⟨127813,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n482_0_0j0
  · exact n482_0_0j1
  · exact n482_0_0j2
  · exact n482_0_0j3
  · exact n482_0_0j4
  · exact n482_0_0j5
  · exact n482_0_0j6
  · exact n482_0_0j7
  · exact n482_0_0j8
  · exact n482_0_0j9
  · exact n482_0_0j10
private theorem n483_0_0j0 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t0
private theorem n483_0_0j1 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t1
private theorem n483_0_0j2 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t2
private theorem n483_0_0j3 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t3
private theorem n483_0_0j5 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t5
private theorem n483_0_0j6 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n483_0_0v (fun _ => activeSpan0) n483_0_0t6
private theorem n483_0_0j7 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t7
private theorem n483_0_0j8 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t8
private theorem n483_0_0j9 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n483_0_0v (by simp) n483_0_0t9
private theorem n483_0_0j4 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue483_valid endpointValue484_valid endpointPass483_4
private theorem n483_0_0j10 : SpanFeatureComponent (atomOwner ⟨483,by decide⟩) 0 (⟨127813,28311552,by decide,by decide⟩ : ℚ) (⟨1859,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue483_valid endpointValue484_valid endpointPass483_10
theorem atomReplay483 : Numerics.SpanFeatureBounds (atomOwner ⟨483,by decide⟩) (atomSpan ⟨483,by decide⟩) (atomLeft ⟨483,by decide⟩) (atomRight ⟨483,by decide⟩) := by
  have hs : atomSpan ⟨483,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨483,by decide⟩ = (⟨127813,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨483,by decide⟩ = (⟨1859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n483_0_0j0
  · exact n483_0_0j1
  · exact n483_0_0j2
  · exact n483_0_0j3
  · exact n483_0_0j4
  · exact n483_0_0j5
  · exact n483_0_0j6
  · exact n483_0_0j7
  · exact n483_0_0j8
  · exact n483_0_0j9
  · exact n483_0_0j10
private theorem n484_0_0j0 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t0
private theorem n484_0_0j1 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t1
private theorem n484_0_0j2 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t2
private theorem n484_0_0j3 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t3
private theorem n484_0_0j5 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t5
private theorem n484_0_0j6 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n484_0_0v (fun _ => activeSpan0) n484_0_0t6
private theorem n484_0_0j7 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t7
private theorem n484_0_0j8 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t8
private theorem n484_0_0j9 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n484_0_0v (by simp) n484_0_0t9
private theorem n484_0_0j4 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue484_valid endpointValue485_valid endpointPass484_4
private theorem n484_0_0j10 : SpanFeatureComponent (atomOwner ⟨484,by decide⟩) 0 (⟨1859,409600,by decide,by decide⟩ : ℚ) (⟨81133,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue484_valid endpointValue485_valid endpointPass484_10
theorem atomReplay484 : Numerics.SpanFeatureBounds (atomOwner ⟨484,by decide⟩) (atomSpan ⟨484,by decide⟩) (atomLeft ⟨484,by decide⟩) (atomRight ⟨484,by decide⟩) := by
  have hs : atomSpan ⟨484,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨484,by decide⟩ = (⟨1859,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨484,by decide⟩ = (⟨81133,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n484_0_0j0
  · exact n484_0_0j1
  · exact n484_0_0j2
  · exact n484_0_0j3
  · exact n484_0_0j4
  · exact n484_0_0j5
  · exact n484_0_0j6
  · exact n484_0_0j7
  · exact n484_0_0j8
  · exact n484_0_0j9
  · exact n484_0_0j10
private theorem n485_0_0j0 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t0
private theorem n485_0_0j1 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t1
private theorem n485_0_0j2 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t2
private theorem n485_0_0j3 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t3
private theorem n485_0_0j5 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t5
private theorem n485_0_0j6 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n485_0_0v (fun _ => activeSpan0) n485_0_0t6
private theorem n485_0_0j7 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t7
private theorem n485_0_0j8 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t8
private theorem n485_0_0j9 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n485_0_0v (by simp) n485_0_0t9
private theorem n485_0_0j4 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue485_valid endpointValue486_valid endpointPass485_4
private theorem n485_0_0j10 : SpanFeatureComponent (atomOwner ⟨485,by decide⟩) 0 (⟨81133,17694720,by decide,by decide⟩ : ℚ) (⟨1,216,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue485_valid endpointValue486_valid endpointPass485_10
theorem atomReplay485 : Numerics.SpanFeatureBounds (atomOwner ⟨485,by decide⟩) (atomSpan ⟨485,by decide⟩) (atomLeft ⟨485,by decide⟩) (atomRight ⟨485,by decide⟩) := by
  have hs : atomSpan ⟨485,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨485,by decide⟩ = (⟨81133,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨485,by decide⟩ = (⟨1,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n485_0_0j0
  · exact n485_0_0j1
  · exact n485_0_0j2
  · exact n485_0_0j3
  · exact n485_0_0j4
  · exact n485_0_0j5
  · exact n485_0_0j6
  · exact n485_0_0j7
  · exact n485_0_0j8
  · exact n485_0_0j9
  · exact n485_0_0j10
private theorem n486_0_0j0 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t0
private theorem n486_0_0j1 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t1
private theorem n486_0_0j2 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t2
private theorem n486_0_0j3 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t3
private theorem n486_0_0j5 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t5
private theorem n486_0_0j6 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n486_0_0v (fun _ => activeSpan0) n486_0_0t6
private theorem n486_0_0j7 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t7
private theorem n486_0_0j8 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t8
private theorem n486_0_0j9 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n486_0_0v (by simp) n486_0_0t9
private theorem n486_0_0j4 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue486_valid endpointValue487_valid endpointPass486_4
private theorem n486_0_0j10 : SpanFeatureComponent (atomOwner ⟨486,by decide⟩) 0 (⟨1,216,by decide,by decide⟩ : ℚ) (⟨15309,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue486_valid endpointValue487_valid endpointPass486_10
theorem atomReplay486 : Numerics.SpanFeatureBounds (atomOwner ⟨486,by decide⟩) (atomSpan ⟨486,by decide⟩) (atomLeft ⟨486,by decide⟩) (atomRight ⟨486,by decide⟩) := by
  have hs : atomSpan ⟨486,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨486,by decide⟩ = (⟨1,216,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨486,by decide⟩ = (⟨15309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n486_0_0j0
  · exact n486_0_0j1
  · exact n486_0_0j2
  · exact n486_0_0j3
  · exact n486_0_0j4
  · exact n486_0_0j5
  · exact n486_0_0j6
  · exact n486_0_0j7
  · exact n486_0_0j8
  · exact n486_0_0j9
  · exact n486_0_0j10
private theorem n487_0_0j0 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t0
private theorem n487_0_0j1 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t1
private theorem n487_0_0j2 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t2
private theorem n487_0_0j3 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t3
private theorem n487_0_0j5 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t5
private theorem n487_0_0j6 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n487_0_0v (fun _ => activeSpan0) n487_0_0t6
private theorem n487_0_0j7 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t7
private theorem n487_0_0j8 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t8
private theorem n487_0_0j9 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n487_0_0v (by simp) n487_0_0t9
private theorem n487_0_0j4 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue487_valid endpointValue488_valid endpointPass487_4
private theorem n487_0_0j10 : SpanFeatureComponent (atomOwner ⟨487,by decide⟩) 0 (⟨15309,3276800,by decide,by decide⟩ : ℚ) (⟨52111,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue487_valid endpointValue488_valid endpointPass487_10
theorem atomReplay487 : Numerics.SpanFeatureBounds (atomOwner ⟨487,by decide⟩) (atomSpan ⟨487,by decide⟩) (atomLeft ⟨487,by decide⟩) (atomRight ⟨487,by decide⟩) := by
  have hs : atomSpan ⟨487,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨487,by decide⟩ = (⟨15309,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨487,by decide⟩ = (⟨52111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n487_0_0j0
  · exact n487_0_0j1
  · exact n487_0_0j2
  · exact n487_0_0j3
  · exact n487_0_0j4
  · exact n487_0_0j5
  · exact n487_0_0j6
  · exact n487_0_0j7
  · exact n487_0_0j8
  · exact n487_0_0j9
  · exact n487_0_0j10
private theorem n488_0_0j0 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t0
private theorem n488_0_0j1 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t1
private theorem n488_0_0j2 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t2
private theorem n488_0_0j3 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t3
private theorem n488_0_0j5 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t5
private theorem n488_0_0j6 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n488_0_0v (fun _ => activeSpan0) n488_0_0t6
private theorem n488_0_0j7 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t7
private theorem n488_0_0j8 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t8
private theorem n488_0_0j9 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n488_0_0v (by simp) n488_0_0t9
private theorem n488_0_0j4 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue488_valid endpointValue489_valid endpointPass488_4
private theorem n488_0_0j10 : SpanFeatureComponent (atomOwner ⟨488,by decide⟩) 0 (⟨52111,11059200,by decide,by decide⟩ : ℚ) (⟨420229,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue488_valid endpointValue489_valid endpointPass488_10
theorem atomReplay488 : Numerics.SpanFeatureBounds (atomOwner ⟨488,by decide⟩) (atomSpan ⟨488,by decide⟩) (atomLeft ⟨488,by decide⟩) (atomRight ⟨488,by decide⟩) := by
  have hs : atomSpan ⟨488,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨488,by decide⟩ = (⟨52111,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨488,by decide⟩ = (⟨420229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n488_0_0j0
  · exact n488_0_0j1
  · exact n488_0_0j2
  · exact n488_0_0j3
  · exact n488_0_0j4
  · exact n488_0_0j5
  · exact n488_0_0j6
  · exact n488_0_0j7
  · exact n488_0_0j8
  · exact n488_0_0j9
  · exact n488_0_0j10
private theorem n489_0_0j0 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t0
private theorem n489_0_0j1 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t1
private theorem n489_0_0j2 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t2
private theorem n489_0_0j3 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t3
private theorem n489_0_0j5 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t5
private theorem n489_0_0j6 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n489_0_0v (fun _ => activeSpan0) n489_0_0t6
private theorem n489_0_0j7 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t7
private theorem n489_0_0j8 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t8
private theorem n489_0_0j9 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n489_0_0v (by simp) n489_0_0t9
private theorem n489_0_0j4 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue489_valid endpointValue490_valid endpointPass489_4
private theorem n489_0_0j10 : SpanFeatureComponent (atomOwner ⟨489,by decide⟩) 0 (⟨420229,88473600,by decide,by decide⟩ : ℚ) (⟨49,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue489_valid endpointValue490_valid endpointPass489_10
theorem atomReplay489 : Numerics.SpanFeatureBounds (atomOwner ⟨489,by decide⟩) (atomSpan ⟨489,by decide⟩) (atomLeft ⟨489,by decide⟩) (atomRight ⟨489,by decide⟩) := by
  have hs : atomSpan ⟨489,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨489,by decide⟩ = (⟨420229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨489,by decide⟩ = (⟨49,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n489_0_0j0
  · exact n489_0_0j1
  · exact n489_0_0j2
  · exact n489_0_0j3
  · exact n489_0_0j4
  · exact n489_0_0j5
  · exact n489_0_0j6
  · exact n489_0_0j7
  · exact n489_0_0j8
  · exact n489_0_0j9
  · exact n489_0_0j10
private theorem n490_0_0j0 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t0
private theorem n490_0_0j1 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t1
private theorem n490_0_0j2 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t2
private theorem n490_0_0j3 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t3
private theorem n490_0_0j5 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t5
private theorem n490_0_0j6 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n490_0_0v (fun _ => activeSpan0) n490_0_0t6
private theorem n490_0_0j7 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t7
private theorem n490_0_0j8 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t8
private theorem n490_0_0j9 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n490_0_0v (by simp) n490_0_0t9
private theorem n490_0_0j4 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue490_valid endpointValue491_valid endpointPass490_4
private theorem n490_0_0j10 : SpanFeatureComponent (atomOwner ⟨490,by decide⟩) 0 (⟨49,10240,by decide,by decide⟩ : ℚ) (⟨17051,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue490_valid endpointValue491_valid endpointPass490_10
theorem atomReplay490 : Numerics.SpanFeatureBounds (atomOwner ⟨490,by decide⟩) (atomSpan ⟨490,by decide⟩) (atomLeft ⟨490,by decide⟩) (atomRight ⟨490,by decide⟩) := by
  have hs : atomSpan ⟨490,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨490,by decide⟩ = (⟨49,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨490,by decide⟩ = (⟨17051,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n490_0_0j0
  · exact n490_0_0j1
  · exact n490_0_0j2
  · exact n490_0_0j3
  · exact n490_0_0j4
  · exact n490_0_0j5
  · exact n490_0_0j6
  · exact n490_0_0j7
  · exact n490_0_0j8
  · exact n490_0_0j9
  · exact n490_0_0j10
private theorem n491_0_0j0 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t0
private theorem n491_0_0j1 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t1
private theorem n491_0_0j2 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t2
private theorem n491_0_0j3 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t3
private theorem n491_0_0j5 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t5
private theorem n491_0_0j6 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n491_0_0v (fun _ => activeSpan0) n491_0_0t6
private theorem n491_0_0j7 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t7
private theorem n491_0_0j8 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t8
private theorem n491_0_0j9 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n491_0_0v (by simp) n491_0_0t9
private theorem n491_0_0j4 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue491_valid endpointValue492_valid endpointPass491_4
private theorem n491_0_0j10 : SpanFeatureComponent (atomOwner ⟨491,by decide⟩) 0 (⟨17051,3538944,by decide,by decide⟩ : ℚ) (⟨53621,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue491_valid endpointValue492_valid endpointPass491_10
theorem atomReplay491 : Numerics.SpanFeatureBounds (atomOwner ⟨491,by decide⟩) (atomSpan ⟨491,by decide⟩) (atomLeft ⟨491,by decide⟩) (atomRight ⟨491,by decide⟩) := by
  have hs : atomSpan ⟨491,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨491,by decide⟩ = (⟨17051,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨491,by decide⟩ = (⟨53621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n491_0_0j0
  · exact n491_0_0j1
  · exact n491_0_0j2
  · exact n491_0_0j3
  · exact n491_0_0j4
  · exact n491_0_0j5
  · exact n491_0_0j6
  · exact n491_0_0j7
  · exact n491_0_0j8
  · exact n491_0_0j9
  · exact n491_0_0j10
private theorem n492_0_0j0 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t0
private theorem n492_0_0j1 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t1
private theorem n492_0_0j2 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t2
private theorem n492_0_0j3 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t3
private theorem n492_0_0j5 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t5
private theorem n492_0_0j6 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n492_0_0v (fun _ => activeSpan0) n492_0_0t6
private theorem n492_0_0j7 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t7
private theorem n492_0_0j8 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t8
private theorem n492_0_0j9 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n492_0_0v (by simp) n492_0_0t9
private theorem n492_0_0j4 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue492_valid endpointValue493_valid endpointPass492_4
private theorem n492_0_0j10 : SpanFeatureComponent (atomOwner ⟨492,by decide⟩) 0 (⟨53621,11059200,by decide,by decide⟩ : ℚ) (⟨847,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue492_valid endpointValue493_valid endpointPass492_10
theorem atomReplay492 : Numerics.SpanFeatureBounds (atomOwner ⟨492,by decide⟩) (atomSpan ⟨492,by decide⟩) (atomLeft ⟨492,by decide⟩) (atomRight ⟨492,by decide⟩) := by
  have hs : atomSpan ⟨492,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨492,by decide⟩ = (⟨53621,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨492,by decide⟩ = (⟨847,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n492_0_0j0
  · exact n492_0_0j1
  · exact n492_0_0j2
  · exact n492_0_0j3
  · exact n492_0_0j4
  · exact n492_0_0j5
  · exact n492_0_0j6
  · exact n492_0_0j7
  · exact n492_0_0j8
  · exact n492_0_0j9
  · exact n492_0_0j10
private theorem n493_0_0j0 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t0
private theorem n493_0_0j1 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t1
private theorem n493_0_0j2 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t2
private theorem n493_0_0j3 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t3
private theorem n493_0_0j5 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t5
private theorem n493_0_0j6 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n493_0_0v (fun _ => activeSpan0) n493_0_0t6
private theorem n493_0_0j7 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t7
private theorem n493_0_0j8 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t8
private theorem n493_0_0j9 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n493_0_0v (by simp) n493_0_0t9
private theorem n493_0_0j4 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue493_valid endpointValue494_valid endpointPass493_4
private theorem n493_0_0j10 : SpanFeatureComponent (atomOwner ⟨493,by decide⟩) 0 (⟨847,172800,by decide,by decide⟩ : ℚ) (⟨81,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue493_valid endpointValue494_valid endpointPass493_10
theorem atomReplay493 : Numerics.SpanFeatureBounds (atomOwner ⟨493,by decide⟩) (atomSpan ⟨493,by decide⟩) (atomLeft ⟨493,by decide⟩) (atomRight ⟨493,by decide⟩) := by
  have hs : atomSpan ⟨493,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨493,by decide⟩ = (⟨847,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨493,by decide⟩ = (⟨81,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n493_0_0j0
  · exact n493_0_0j1
  · exact n493_0_0j2
  · exact n493_0_0j3
  · exact n493_0_0j4
  · exact n493_0_0j5
  · exact n493_0_0j6
  · exact n493_0_0j7
  · exact n493_0_0j8
  · exact n493_0_0j9
  · exact n493_0_0j10
private theorem n494_0_0j0 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t0
private theorem n494_0_0j1 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t1
private theorem n494_0_0j2 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t2
private theorem n494_0_0j3 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t3
private theorem n494_0_0j5 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t5
private theorem n494_0_0j6 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n494_0_0v (fun _ => activeSpan0) n494_0_0t6
private theorem n494_0_0j7 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t7
private theorem n494_0_0j8 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t8
private theorem n494_0_0j9 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n494_0_0v (by simp) n494_0_0t9
private theorem n494_0_0j4 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue494_valid endpointValue495_valid endpointPass494_4
private theorem n494_0_0j10 : SpanFeatureComponent (atomOwner ⟨494,by decide⟩) 0 (⟨81,16384,by decide,by decide⟩ : ℚ) (⟨6877,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue494_valid endpointValue495_valid endpointPass494_10
theorem atomReplay494 : Numerics.SpanFeatureBounds (atomOwner ⟨494,by decide⟩) (atomSpan ⟨494,by decide⟩) (atomLeft ⟨494,by decide⟩) (atomRight ⟨494,by decide⟩) := by
  have hs : atomSpan ⟨494,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨494,by decide⟩ = (⟨81,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨494,by decide⟩ = (⟨6877,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n494_0_0j0
  · exact n494_0_0j1
  · exact n494_0_0j2
  · exact n494_0_0j3
  · exact n494_0_0j4
  · exact n494_0_0j5
  · exact n494_0_0j6
  · exact n494_0_0j7
  · exact n494_0_0j8
  · exact n494_0_0j9
  · exact n494_0_0j10
private theorem n495_0_0j0 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t0
private theorem n495_0_0j1 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t1
private theorem n495_0_0j2 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t2
private theorem n495_0_0j3 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t3
private theorem n495_0_0j5 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t5
private theorem n495_0_0j6 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes0) n495_0_0v (fun _ => activeSpan0) n495_0_0t6
private theorem n495_0_0j7 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t7
private theorem n495_0_0j8 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t8
private theorem n495_0_0j9 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n495_0_0v (by simp) n495_0_0t9
private theorem n495_0_0j4 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion7.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue495_valid endpointValue496_valid endpointPass495_4
private theorem n495_0_0j10 : SpanFeatureComponent (atomOwner ⟨495,by decide⟩) 0 (⟨6877,1382400,by decide,by decide⟩ : ℚ) (⟨1,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion228.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue495_valid endpointValue496_valid endpointPass495_10
theorem atomReplay495 : Numerics.SpanFeatureBounds (atomOwner ⟨495,by decide⟩) (atomSpan ⟨495,by decide⟩) (atomLeft ⟨495,by decide⟩) (atomRight ⟨495,by decide⟩) := by
  have hs : atomSpan ⟨495,by decide⟩ = 0 := by decide +kernel
  have hl : atomLeft ⟨495,by decide⟩ = (⟨6877,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨495,by decide⟩ = (⟨1,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n495_0_0j0
  · exact n495_0_0j1
  · exact n495_0_0j2
  · exact n495_0_0j3
  · exact n495_0_0j4
  · exact n495_0_0j5
  · exact n495_0_0j6
  · exact n495_0_0j7
  · exact n495_0_0j8
  · exact n495_0_0j9
  · exact n495_0_0j10
private theorem n496_0_0j0 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t0
private theorem n496_0_0j1 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t1
private theorem n496_0_0j2 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t2
private theorem n496_0_0j3 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t3
private theorem n496_0_0j5 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t5
private theorem n496_0_0j6 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n496_0_0v (fun _ => activeSpan1) n496_0_0t6
private theorem n496_0_0j7 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t7
private theorem n496_0_0j8 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t8
private theorem n496_0_0j9 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n496_0_0v (by simp) n496_0_0t9
private theorem n496_0_0j4 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue496_valid endpointValue497_valid endpointPass496_4
private theorem n496_0_0j10 : SpanFeatureComponent (atomOwner ⟨496,by decide⟩) 1 (⟨1,200,by decide,by decide⟩ : ℚ) (⟨6947,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue496_valid endpointValue497_valid endpointPass496_10
theorem atomReplay496 : Numerics.SpanFeatureBounds (atomOwner ⟨496,by decide⟩) (atomSpan ⟨496,by decide⟩) (atomLeft ⟨496,by decide⟩) (atomRight ⟨496,by decide⟩) := by
  have hs : atomSpan ⟨496,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨496,by decide⟩ = (⟨1,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨496,by decide⟩ = (⟨6947,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n496_0_0j0
  · exact n496_0_0j1
  · exact n496_0_0j2
  · exact n496_0_0j3
  · exact n496_0_0j4
  · exact n496_0_0j5
  · exact n496_0_0j6
  · exact n496_0_0j7
  · exact n496_0_0j8
  · exact n496_0_0j9
  · exact n496_0_0j10
private theorem n497_0_0j0 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t0
private theorem n497_0_0j1 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t1
private theorem n497_0_0j2 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t2
private theorem n497_0_0j3 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t3
private theorem n497_0_0j5 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t5
private theorem n497_0_0j6 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n497_0_0v (fun _ => activeSpan1) n497_0_0t6
private theorem n497_0_0j7 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t7
private theorem n497_0_0j8 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t8
private theorem n497_0_0j9 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n497_0_0v (by simp) n497_0_0t9
private theorem n497_0_0j4 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue497_valid endpointValue498_valid endpointPass497_4
private theorem n497_0_0j10 : SpanFeatureComponent (atomOwner ⟨497,by decide⟩) 1 (⟨6947,1382400,by decide,by decide⟩ : ℚ) (⟨2071,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue497_valid endpointValue498_valid endpointPass497_10
theorem atomReplay497 : Numerics.SpanFeatureBounds (atomOwner ⟨497,by decide⟩) (atomSpan ⟨497,by decide⟩) (atomLeft ⟨497,by decide⟩) (atomRight ⟨497,by decide⟩) := by
  have hs : atomSpan ⟨497,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨497,by decide⟩ = (⟨6947,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨497,by decide⟩ = (⟨2071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n497_0_0j0
  · exact n497_0_0j1
  · exact n497_0_0j2
  · exact n497_0_0j3
  · exact n497_0_0j4
  · exact n497_0_0j5
  · exact n497_0_0j6
  · exact n497_0_0j7
  · exact n497_0_0j8
  · exact n497_0_0j9
  · exact n497_0_0j10
private theorem n498_0_0j0 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t0
private theorem n498_0_0j1 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t1
private theorem n498_0_0j2 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t2
private theorem n498_0_0j3 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t3
private theorem n498_0_0j5 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t5
private theorem n498_0_0j6 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n498_0_0v (fun _ => activeSpan1) n498_0_0t6
private theorem n498_0_0j7 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t7
private theorem n498_0_0j8 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t8
private theorem n498_0_0j9 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n498_0_0v (by simp) n498_0_0t9
private theorem n498_0_0j4 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue498_valid endpointValue499_valid endpointPass498_4
private theorem n498_0_0j10 : SpanFeatureComponent (atomOwner ⟨498,by decide⟩) 1 (⟨2071,409600,by decide,by decide⟩ : ℚ) (⟨881,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue498_valid endpointValue499_valid endpointPass498_10
theorem atomReplay498 : Numerics.SpanFeatureBounds (atomOwner ⟨498,by decide⟩) (atomSpan ⟨498,by decide⟩) (atomLeft ⟨498,by decide⟩) (atomRight ⟨498,by decide⟩) := by
  have hs : atomSpan ⟨498,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨498,by decide⟩ = (⟨2071,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨498,by decide⟩ = (⟨881,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n498_0_0j0
  · exact n498_0_0j1
  · exact n498_0_0j2
  · exact n498_0_0j3
  · exact n498_0_0j4
  · exact n498_0_0j5
  · exact n498_0_0j6
  · exact n498_0_0j7
  · exact n498_0_0j8
  · exact n498_0_0j9
  · exact n498_0_0j10
private theorem n499_0_0j0 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t0
private theorem n499_0_0j1 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t1
private theorem n499_0_0j2 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t2
private theorem n499_0_0j3 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t3
private theorem n499_0_0j5 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t5
private theorem n499_0_0j6 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n499_0_0v (fun _ => activeSpan1) n499_0_0t6
private theorem n499_0_0j7 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t7
private theorem n499_0_0j8 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t8
private theorem n499_0_0j9 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n499_0_0v (by simp) n499_0_0t9
private theorem n499_0_0j4 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue499_valid endpointValue500_valid endpointPass499_4
private theorem n499_0_0j10 : SpanFeatureComponent (atomOwner ⟨499,by decide⟩) 1 (⟨881,172800,by decide,by decide⟩ : ℚ) (⟨56971,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue499_valid endpointValue500_valid endpointPass499_10
theorem atomReplay499 : Numerics.SpanFeatureBounds (atomOwner ⟨499,by decide⟩) (atomSpan ⟨499,by decide⟩) (atomLeft ⟨499,by decide⟩) (atomRight ⟨499,by decide⟩) := by
  have hs : atomSpan ⟨499,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨499,by decide⟩ = (⟨881,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨499,by decide⟩ = (⟨56971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n499_0_0j0
  · exact n499_0_0j1
  · exact n499_0_0j2
  · exact n499_0_0j3
  · exact n499_0_0j4
  · exact n499_0_0j5
  · exact n499_0_0j6
  · exact n499_0_0j7
  · exact n499_0_0j8
  · exact n499_0_0j9
  · exact n499_0_0j10
private theorem n500_0_0j0 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t0
private theorem n500_0_0j1 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t1
private theorem n500_0_0j2 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t2
private theorem n500_0_0j3 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t3
private theorem n500_0_0j5 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t5
private theorem n500_0_0j6 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n500_0_0v (fun _ => activeSpan1) n500_0_0t6
private theorem n500_0_0j7 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t7
private theorem n500_0_0j8 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t8
private theorem n500_0_0j9 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n500_0_0v (by simp) n500_0_0t9
private theorem n500_0_0j4 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue500_valid endpointValue501_valid endpointPass500_4
private theorem n500_0_0j10 : SpanFeatureComponent (atomOwner ⟨500,by decide⟩) 1 (⟨56971,11059200,by decide,by decide⟩ : ℚ) (⟨458461,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue500_valid endpointValue501_valid endpointPass500_10
theorem atomReplay500 : Numerics.SpanFeatureBounds (atomOwner ⟨500,by decide⟩) (atomSpan ⟨500,by decide⟩) (atomLeft ⟨500,by decide⟩) (atomRight ⟨500,by decide⟩) := by
  have hs : atomSpan ⟨500,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨500,by decide⟩ = (⟨56971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨500,by decide⟩ = (⟨458461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n500_0_0j0
  · exact n500_0_0j1
  · exact n500_0_0j2
  · exact n500_0_0j3
  · exact n500_0_0j4
  · exact n500_0_0j5
  · exact n500_0_0j6
  · exact n500_0_0j7
  · exact n500_0_0j8
  · exact n500_0_0j9
  · exact n500_0_0j10
private theorem n501_0_0j0 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t0
private theorem n501_0_0j1 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t1
private theorem n501_0_0j2 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t2
private theorem n501_0_0j3 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t3
private theorem n501_0_0j5 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t5
private theorem n501_0_0j6 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n501_0_0v (fun _ => activeSpan1) n501_0_0t6
private theorem n501_0_0j7 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t7
private theorem n501_0_0j8 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t8
private theorem n501_0_0j9 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n501_0_0v (by simp) n501_0_0t9
private theorem n501_0_0j4 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue501_valid endpointValue502_valid endpointPass501_4
private theorem n501_0_0j10 : SpanFeatureComponent (atomOwner ⟨501,by decide⟩) 1 (⟨458461,88473600,by decide,by decide⟩ : ℚ) (⟨267,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue501_valid endpointValue502_valid endpointPass501_10
theorem atomReplay501 : Numerics.SpanFeatureBounds (atomOwner ⟨501,by decide⟩) (atomSpan ⟨501,by decide⟩) (atomLeft ⟨501,by decide⟩) (atomRight ⟨501,by decide⟩) := by
  have hs : atomSpan ⟨501,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨501,by decide⟩ = (⟨458461,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨501,by decide⟩ = (⟨267,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n501_0_0j0
  · exact n501_0_0j1
  · exact n501_0_0j2
  · exact n501_0_0j3
  · exact n501_0_0j4
  · exact n501_0_0j5
  · exact n501_0_0j6
  · exact n501_0_0j7
  · exact n501_0_0j8
  · exact n501_0_0j9
  · exact n501_0_0j10
private theorem n502_0_0j0 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t0
private theorem n502_0_0j1 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t1
private theorem n502_0_0j2 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t2
private theorem n502_0_0j3 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t3
private theorem n502_0_0j5 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t5
private theorem n502_0_0j6 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n502_0_0v (fun _ => activeSpan1) n502_0_0t6
private theorem n502_0_0j7 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t7
private theorem n502_0_0j8 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t8
private theorem n502_0_0j9 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n502_0_0v (by simp) n502_0_0t9
private theorem n502_0_0j4 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue502_valid endpointValue503_valid endpointPass502_4
private theorem n502_0_0j10 : SpanFeatureComponent (atomOwner ⟨502,by decide⟩) 1 (⟨267,51200,by decide,by decide⟩ : ℚ) (⟨464507,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue502_valid endpointValue503_valid endpointPass502_10
theorem atomReplay502 : Numerics.SpanFeatureBounds (atomOwner ⟨502,by decide⟩) (atomSpan ⟨502,by decide⟩) (atomLeft ⟨502,by decide⟩) (atomRight ⟨502,by decide⟩) := by
  have hs : atomSpan ⟨502,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨502,by decide⟩ = (⟨267,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨502,by decide⟩ = (⟨464507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n502_0_0j0
  · exact n502_0_0j1
  · exact n502_0_0j2
  · exact n502_0_0j3
  · exact n502_0_0j4
  · exact n502_0_0j5
  · exact n502_0_0j6
  · exact n502_0_0j7
  · exact n502_0_0j8
  · exact n502_0_0j9
  · exact n502_0_0j10
private theorem n503_0_0j0 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t0
private theorem n503_0_0j1 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t1
private theorem n503_0_0j2 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t2
private theorem n503_0_0j3 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t3
private theorem n503_0_0j5 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t5
private theorem n503_0_0j6 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n503_0_0v (fun _ => activeSpan1) n503_0_0t6
private theorem n503_0_0j7 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t7
private theorem n503_0_0j8 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t8
private theorem n503_0_0j9 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n503_0_0v (by simp) n503_0_0t9
private theorem n503_0_0j4 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue503_valid endpointValue504_valid endpointPass503_4
private theorem n503_0_0j10 : SpanFeatureComponent (atomOwner ⟨503,by decide⟩) 1 (⟨464507,88473600,by decide,by decide⟩ : ℚ) (⟨58481,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue503_valid endpointValue504_valid endpointPass503_10
theorem atomReplay503 : Numerics.SpanFeatureBounds (atomOwner ⟨503,by decide⟩) (atomSpan ⟨503,by decide⟩) (atomLeft ⟨503,by decide⟩) (atomRight ⟨503,by decide⟩) := by
  have hs : atomSpan ⟨503,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨503,by decide⟩ = (⟨464507,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨503,by decide⟩ = (⟨58481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n503_0_0j0
  · exact n503_0_0j1
  · exact n503_0_0j2
  · exact n503_0_0j3
  · exact n503_0_0j4
  · exact n503_0_0j5
  · exact n503_0_0j6
  · exact n503_0_0j7
  · exact n503_0_0j8
  · exact n503_0_0j9
  · exact n503_0_0j10
private theorem n504_0_0j0 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t0
private theorem n504_0_0j1 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t1
private theorem n504_0_0j2 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t2
private theorem n504_0_0j3 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t3
private theorem n504_0_0j5 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t5
private theorem n504_0_0j6 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n504_0_0v (fun _ => activeSpan1) n504_0_0t6
private theorem n504_0_0j7 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t7
private theorem n504_0_0j8 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t8
private theorem n504_0_0j9 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n504_0_0v (by simp) n504_0_0t9
private theorem n504_0_0j4 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue504_valid endpointValue505_valid endpointPass504_4
private theorem n504_0_0j10 : SpanFeatureComponent (atomOwner ⟨504,by decide⟩) 1 (⟨58481,11059200,by decide,by decide⟩ : ℚ) (⟨17459,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue504_valid endpointValue505_valid endpointPass504_10
theorem atomReplay504 : Numerics.SpanFeatureBounds (atomOwner ⟨504,by decide⟩) (atomSpan ⟨504,by decide⟩) (atomLeft ⟨504,by decide⟩) (atomRight ⟨504,by decide⟩) := by
  have hs : atomSpan ⟨504,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨504,by decide⟩ = (⟨58481,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨504,by decide⟩ = (⟨17459,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n504_0_0j0
  · exact n504_0_0j1
  · exact n504_0_0j2
  · exact n504_0_0j3
  · exact n504_0_0j4
  · exact n504_0_0j5
  · exact n504_0_0j6
  · exact n504_0_0j7
  · exact n504_0_0j8
  · exact n504_0_0j9
  · exact n504_0_0j10
private theorem n505_0_0j0 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t0
private theorem n505_0_0j1 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t1
private theorem n505_0_0j2 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t2
private theorem n505_0_0j3 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t3
private theorem n505_0_0j5 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t5
private theorem n505_0_0j6 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n505_0_0v (fun _ => activeSpan1) n505_0_0t6
private theorem n505_0_0j7 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t7
private theorem n505_0_0j8 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t8
private theorem n505_0_0j9 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n505_0_0v (by simp) n505_0_0t9
private theorem n505_0_0j4 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue505_valid endpointValue506_valid endpointPass505_4
private theorem n505_0_0j10 : SpanFeatureComponent (atomOwner ⟨505,by decide⟩) 1 (⟨17459,3276800,by decide,by decide⟩ : ℚ) (⟨29,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue505_valid endpointValue506_valid endpointPass505_10
theorem atomReplay505 : Numerics.SpanFeatureBounds (atomOwner ⟨505,by decide⟩) (atomSpan ⟨505,by decide⟩) (atomLeft ⟨505,by decide⟩) (atomRight ⟨505,by decide⟩) := by
  have hs : atomSpan ⟨505,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨505,by decide⟩ = (⟨17459,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨505,by decide⟩ = (⟨29,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n505_0_0j0
  · exact n505_0_0j1
  · exact n505_0_0j2
  · exact n505_0_0j3
  · exact n505_0_0j4
  · exact n505_0_0j5
  · exact n505_0_0j6
  · exact n505_0_0j7
  · exact n505_0_0j8
  · exact n505_0_0j9
  · exact n505_0_0j10
private theorem n506_0_0j0 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t0
private theorem n506_0_0j1 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t1
private theorem n506_0_0j2 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t2
private theorem n506_0_0j3 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t3
private theorem n506_0_0j5 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t5
private theorem n506_0_0j6 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n506_0_0v (fun _ => activeSpan1) n506_0_0t6
private theorem n506_0_0j7 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t7
private theorem n506_0_0j8 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t8
private theorem n506_0_0j9 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n506_0_0v (by simp) n506_0_0t9
private theorem n506_0_0j4 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue506_valid endpointValue507_valid endpointPass506_4
private theorem n506_0_0j10 : SpanFeatureComponent (atomOwner ⟨506,by decide⟩) 1 (⟨29,5400,by decide,by decide⟩ : ℚ) (⟨479071,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue506_valid endpointValue507_valid endpointPass506_10
theorem atomReplay506 : Numerics.SpanFeatureBounds (atomOwner ⟨506,by decide⟩) (atomSpan ⟨506,by decide⟩) (atomLeft ⟨506,by decide⟩) (atomRight ⟨506,by decide⟩) := by
  have hs : atomSpan ⟨506,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨506,by decide⟩ = (⟨29,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨506,by decide⟩ = (⟨479071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n506_0_0j0
  · exact n506_0_0j1
  · exact n506_0_0j2
  · exact n506_0_0j3
  · exact n506_0_0j4
  · exact n506_0_0j5
  · exact n506_0_0j6
  · exact n506_0_0j7
  · exact n506_0_0j8
  · exact n506_0_0j9
  · exact n506_0_0j10
private theorem n507_0_0j0 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t0
private theorem n507_0_0j1 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t1
private theorem n507_0_0j2 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t2
private theorem n507_0_0j3 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t3
private theorem n507_0_0j5 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t5
private theorem n507_0_0j6 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n507_0_0v (fun _ => activeSpan1) n507_0_0t6
private theorem n507_0_0j7 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t7
private theorem n507_0_0j8 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t8
private theorem n507_0_0j9 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n507_0_0v (by simp) n507_0_0t9
private theorem n507_0_0j4 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue507_valid endpointValue508_valid endpointPass507_4
private theorem n507_0_0j10 : SpanFeatureComponent (atomOwner ⟨507,by decide⟩) 1 (⟨479071,88473600,by decide,by decide⟩ : ℚ) (⟨2237,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue507_valid endpointValue508_valid endpointPass507_10
theorem atomReplay507 : Numerics.SpanFeatureBounds (atomOwner ⟨507,by decide⟩) (atomSpan ⟨507,by decide⟩) (atomLeft ⟨507,by decide⟩) (atomRight ⟨507,by decide⟩) := by
  have hs : atomSpan ⟨507,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨507,by decide⟩ = (⟨479071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨507,by decide⟩ = (⟨2237,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n507_0_0j0
  · exact n507_0_0j1
  · exact n507_0_0j2
  · exact n507_0_0j3
  · exact n507_0_0j4
  · exact n507_0_0j5
  · exact n507_0_0j6
  · exact n507_0_0j7
  · exact n507_0_0j8
  · exact n507_0_0j9
  · exact n507_0_0j10
private theorem n508_0_0j0 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t0
private theorem n508_0_0j1 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t1
private theorem n508_0_0j2 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t2
private theorem n508_0_0j3 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t3
private theorem n508_0_0j5 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t5
private theorem n508_0_0j6 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n508_0_0v (fun _ => activeSpan1) n508_0_0t6
private theorem n508_0_0j7 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t7
private theorem n508_0_0j8 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t8
private theorem n508_0_0j9 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n508_0_0v (by simp) n508_0_0t9
private theorem n508_0_0j4 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue508_valid endpointValue509_valid endpointPass508_4
private theorem n508_0_0j10 : SpanFeatureComponent (atomOwner ⟨508,by decide⟩) 1 (⟨2237,409600,by decide,by decide⟩ : ℚ) (⟨487493,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue508_valid endpointValue509_valid endpointPass508_10
theorem atomReplay508 : Numerics.SpanFeatureBounds (atomOwner ⟨508,by decide⟩) (atomSpan ⟨508,by decide⟩) (atomLeft ⟨508,by decide⟩) (atomRight ⟨508,by decide⟩) := by
  have hs : atomSpan ⟨508,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨508,by decide⟩ = (⟨2237,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨508,by decide⟩ = (⟨487493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n508_0_0j0
  · exact n508_0_0j1
  · exact n508_0_0j2
  · exact n508_0_0j3
  · exact n508_0_0j4
  · exact n508_0_0j5
  · exact n508_0_0j6
  · exact n508_0_0j7
  · exact n508_0_0j8
  · exact n508_0_0j9
  · exact n508_0_0j10
private theorem n509_0_0j0 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t0
private theorem n509_0_0j1 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t1
private theorem n509_0_0j2 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t2
private theorem n509_0_0j3 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t3
private theorem n509_0_0j5 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t5
private theorem n509_0_0j6 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n509_0_0v (fun _ => activeSpan1) n509_0_0t6
private theorem n509_0_0j7 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t7
private theorem n509_0_0j8 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t8
private theorem n509_0_0j9 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n509_0_0v (by simp) n509_0_0t9
private theorem n509_0_0j4 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue509_valid endpointValue510_valid endpointPass509_4
private theorem n509_0_0j10 : SpanFeatureComponent (atomOwner ⟨509,by decide⟩) 1 (⟨487493,88473600,by decide,by decide⟩ : ℚ) (⟨7687,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue509_valid endpointValue510_valid endpointPass509_10
theorem atomReplay509 : Numerics.SpanFeatureBounds (atomOwner ⟨509,by decide⟩) (atomSpan ⟨509,by decide⟩) (atomLeft ⟨509,by decide⟩) (atomRight ⟨509,by decide⟩) := by
  have hs : atomSpan ⟨509,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨509,by decide⟩ = (⟨487493,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨509,by decide⟩ = (⟨7687,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n509_0_0j0
  · exact n509_0_0j1
  · exact n509_0_0j2
  · exact n509_0_0j3
  · exact n509_0_0j4
  · exact n509_0_0j5
  · exact n509_0_0j6
  · exact n509_0_0j7
  · exact n509_0_0j8
  · exact n509_0_0j9
  · exact n509_0_0j10
private theorem n510_0_0j0 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t0
private theorem n510_0_0j1 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t1
private theorem n510_0_0j2 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t2
private theorem n510_0_0j3 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t3
private theorem n510_0_0j5 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t5
private theorem n510_0_0j6 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n510_0_0v (fun _ => activeSpan1) n510_0_0t6
private theorem n510_0_0j7 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t7
private theorem n510_0_0j8 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t8
private theorem n510_0_0j9 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n510_0_0v (by simp) n510_0_0t9
private theorem n510_0_0j4 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue510_valid endpointValue511_valid endpointPass510_4
private theorem n510_0_0j10 : SpanFeatureComponent (atomOwner ⟨510,by decide⟩) 1 (⟨7687,1382400,by decide,by decide⟩ : ℚ) (⟨18393,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue510_valid endpointValue511_valid endpointPass510_10
theorem atomReplay510 : Numerics.SpanFeatureBounds (atomOwner ⟨510,by decide⟩) (atomSpan ⟨510,by decide⟩) (atomLeft ⟨510,by decide⟩) (atomRight ⟨510,by decide⟩) := by
  have hs : atomSpan ⟨510,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨510,by decide⟩ = (⟨7687,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨510,by decide⟩ = (⟨18393,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n510_0_0j0
  · exact n510_0_0j1
  · exact n510_0_0j2
  · exact n510_0_0j3
  · exact n510_0_0j4
  · exact n510_0_0j5
  · exact n510_0_0j6
  · exact n510_0_0j7
  · exact n510_0_0j8
  · exact n510_0_0j9
  · exact n510_0_0j10
private theorem n511_0_0j0 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t0
private theorem n511_0_0j1 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t1
private theorem n511_0_0j2 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t2
private theorem n511_0_0j3 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t3
private theorem n511_0_0j5 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t5
private theorem n511_0_0j6 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes1) n511_0_0v (fun _ => activeSpan1) n511_0_0t6
private theorem n511_0_0j7 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t7
private theorem n511_0_0j8 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t8
private theorem n511_0_0j9 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n511_0_0v (by simp) n511_0_0t9
private theorem n511_0_0j4 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion8.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue511_valid endpointValue512_valid endpointPass511_4
private theorem n511_0_0j10 : SpanFeatureComponent (atomOwner ⟨511,by decide⟩) 1 (⟨18393,3276800,by decide,by decide⟩ : ℚ) (⟨62677,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion229.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue511_valid endpointValue512_valid endpointPass511_10
theorem atomReplay511 : Numerics.SpanFeatureBounds (atomOwner ⟨511,by decide⟩) (atomSpan ⟨511,by decide⟩) (atomLeft ⟨511,by decide⟩) (atomRight ⟨511,by decide⟩) := by
  have hs : atomSpan ⟨511,by decide⟩ = 1 := by decide +kernel
  have hl : atomLeft ⟨511,by decide⟩ = (⟨18393,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨511,by decide⟩ = (⟨62677,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n511_0_0j0
  · exact n511_0_0j1
  · exact n511_0_0j2
  · exact n511_0_0j3
  · exact n511_0_0j4
  · exact n511_0_0j5
  · exact n511_0_0j6
  · exact n511_0_0j7
  · exact n511_0_0j8
  · exact n511_0_0j9
  · exact n511_0_0j10

theorem replayPart15 : CoversIndices AtomReplayed 480 512 := by
  refine coversIndices_of_fin (P := AtomReplayed) 480 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay480
  · intro h
    exact atomReplay481
  · intro h
    exact atomReplay482
  · intro h
    exact atomReplay483
  · intro h
    exact atomReplay484
  · intro h
    exact atomReplay485
  · intro h
    exact atomReplay486
  · intro h
    exact atomReplay487
  · intro h
    exact atomReplay488
  · intro h
    exact atomReplay489
  · intro h
    exact atomReplay490
  · intro h
    exact atomReplay491
  · intro h
    exact atomReplay492
  · intro h
    exact atomReplay493
  · intro h
    exact atomReplay494
  · intro h
    exact atomReplay495
  · intro h
    exact atomReplay496
  · intro h
    exact atomReplay497
  · intro h
    exact atomReplay498
  · intro h
    exact atomReplay499
  · intro h
    exact atomReplay500
  · intro h
    exact atomReplay501
  · intro h
    exact atomReplay502
  · intro h
    exact atomReplay503
  · intro h
    exact atomReplay504
  · intro h
    exact atomReplay505
  · intro h
    exact atomReplay506
  · intro h
    exact atomReplay507
  · intro h
    exact atomReplay508
  · intro h
    exact atomReplay509
  · intro h
    exact atomReplay510
  · intro h
    exact atomReplay511
end Frankl.CertificateFeature
