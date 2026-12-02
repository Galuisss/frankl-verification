import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part332
import Frankl.CertificateFeatureReplay.Part330
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10624_0_0j0 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t0
private theorem n10624_0_0j1 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t1
private theorem n10624_0_0j2 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t2
private theorem n10624_0_0j3 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t3
private theorem n10624_0_0j5 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t5
private theorem n10624_0_0j6 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10624_0_0v (fun _ => activeSpan137) n10624_0_0t6
private theorem n10624_0_0j7 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t7
private theorem n10624_0_0j8 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t8
private theorem n10624_0_0j9 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10624_0_0v (by simp) n10624_0_0t9
private theorem n10624_0_0j4 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10624_valid endpointValue10625_valid endpointPass10624_4
private theorem n10624_0_0j10 : SpanFeatureComponent (atomOwner ⟨10624,by decide⟩) 137 (⟨97293337,141557760,by decide,by decide⟩ : ℚ) (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10624_valid endpointValue10625_valid endpointPass10624_10
theorem atomReplay10624 : Numerics.SpanFeatureBounds (atomOwner ⟨10624,by decide⟩) (atomSpan ⟨10624,by decide⟩) (atomLeft ⟨10624,by decide⟩) (atomRight ⟨10624,by decide⟩) := by
  have hs : atomSpan ⟨10624,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10624,by decide⟩ = (⟨97293337,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10624,by decide⟩ = (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10624_0_0j0
  · exact n10624_0_0j1
  · exact n10624_0_0j2
  · exact n10624_0_0j3
  · exact n10624_0_0j4
  · exact n10624_0_0j5
  · exact n10624_0_0j6
  · exact n10624_0_0j7
  · exact n10624_0_0j8
  · exact n10624_0_0j9
  · exact n10624_0_0j10
private theorem n10625_0_0j0 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t0
private theorem n10625_0_0j1 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t1
private theorem n10625_0_0j2 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t2
private theorem n10625_0_0j3 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t3
private theorem n10625_0_0j5 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t5
private theorem n10625_0_0j6 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10625_0_0v (fun _ => activeSpan137) n10625_0_0t6
private theorem n10625_0_0j7 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t7
private theorem n10625_0_0j8 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t8
private theorem n10625_0_0j9 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10625_0_0v (by simp) n10625_0_0t9
private theorem n10625_0_0j4 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10625_valid endpointValue10626_valid endpointPass10625_4
private theorem n10625_0_0j10 : SpanFeatureComponent (atomOwner ⟨10625,by decide⟩) 137 (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) (⟨144142363,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10625_valid endpointValue10626_valid endpointPass10625_10
theorem atomReplay10625 : Numerics.SpanFeatureBounds (atomOwner ⟨10625,by decide⟩) (atomSpan ⟨10625,by decide⟩) (atomLeft ⟨10625,by decide⟩) (atomRight ⟨10625,by decide⟩) := by
  have hs : atomSpan ⟨10625,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10625,by decide⟩ = (⟨31134309067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10625,by decide⟩ = (⟨144142363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10625_0_0j0
  · exact n10625_0_0j1
  · exact n10625_0_0j2
  · exact n10625_0_0j3
  · exact n10625_0_0j4
  · exact n10625_0_0j5
  · exact n10625_0_0j6
  · exact n10625_0_0j7
  · exact n10625_0_0j8
  · exact n10625_0_0j9
  · exact n10625_0_0j10
private theorem n10626_0_0j0 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t0
private theorem n10626_0_0j1 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t1
private theorem n10626_0_0j2 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t2
private theorem n10626_0_0j3 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t3
private theorem n10626_0_0j5 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t5
private theorem n10626_0_0j6 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10626_0_0v (fun _ => activeSpan137) n10626_0_0t6
private theorem n10626_0_0j7 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t7
private theorem n10626_0_0j8 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t8
private theorem n10626_0_0j9 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10626_0_0v (by simp) n10626_0_0t9
private theorem n10626_0_0j4 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10626_valid endpointValue10627_valid endpointPass10626_4
private theorem n10626_0_0j10 : SpanFeatureComponent (atomOwner ⟨10626,by decide⟩) 137 (⟨144142363,209715200,by decide,by decide⟩ : ℚ) (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10626_valid endpointValue10627_valid endpointPass10626_10
theorem atomReplay10626 : Numerics.SpanFeatureBounds (atomOwner ⟨10626,by decide⟩) (atomSpan ⟨10626,by decide⟩) (atomLeft ⟨10626,by decide⟩) (atomRight ⟨10626,by decide⟩) := by
  have hs : atomSpan ⟨10626,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10626,by decide⟩ = (⟨144142363,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10626,by decide⟩ = (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10626_0_0j0
  · exact n10626_0_0j1
  · exact n10626_0_0j2
  · exact n10626_0_0j3
  · exact n10626_0_0j4
  · exact n10626_0_0j5
  · exact n10626_0_0j6
  · exact n10626_0_0j7
  · exact n10626_0_0j8
  · exact n10626_0_0j9
  · exact n10626_0_0j10
private theorem n10627_0_0j0 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t0
private theorem n10627_0_0j1 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t1
private theorem n10627_0_0j2 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t2
private theorem n10627_0_0j3 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t3
private theorem n10627_0_0j5 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t5
private theorem n10627_0_0j6 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10627_0_0v (fun _ => activeSpan137) n10627_0_0t6
private theorem n10627_0_0j7 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t7
private theorem n10627_0_0j8 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t8
private theorem n10627_0_0j9 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10627_0_0v (by simp) n10627_0_0t9
private theorem n10627_0_0j4 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10627_valid endpointValue10628_valid endpointPass10627_4
private theorem n10627_0_0j10 : SpanFeatureComponent (atomOwner ⟨10627,by decide⟩) 137 (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) (⟨7601473,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10627_valid endpointValue10628_valid endpointPass10627_10
theorem atomReplay10627 : Numerics.SpanFeatureBounds (atomOwner ⟨10627,by decide⟩) (atomSpan ⟨10627,by decide⟩) (atomLeft ⟨10627,by decide⟩) (atomRight ⟨10627,by decide⟩) := by
  have hs : atomSpan ⟨10627,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10627,by decide⟩ = (⟨31135191857,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10627,by decide⟩ = (⟨7601473,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10627_0_0j0
  · exact n10627_0_0j1
  · exact n10627_0_0j2
  · exact n10627_0_0j3
  · exact n10627_0_0j4
  · exact n10627_0_0j5
  · exact n10627_0_0j6
  · exact n10627_0_0j7
  · exact n10627_0_0j8
  · exact n10627_0_0j9
  · exact n10627_0_0j10
private theorem n10628_0_0j0 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t0
private theorem n10628_0_0j1 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t1
private theorem n10628_0_0j2 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t2
private theorem n10628_0_0j3 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t3
private theorem n10628_0_0j5 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t5
private theorem n10628_0_0j6 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10628_0_0v (fun _ => activeSpan137) n10628_0_0t6
private theorem n10628_0_0j7 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t7
private theorem n10628_0_0j8 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t8
private theorem n10628_0_0j9 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10628_0_0v (by simp) n10628_0_0t9
private theorem n10628_0_0j4 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10628_valid endpointValue10629_valid endpointPass10628_4
private theorem n10628_0_0j10 : SpanFeatureComponent (atomOwner ⟨10628,by decide⟩) 137 (⟨7601473,11059200,by decide,by decide⟩ : ℚ) (⟨230637593,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10628_valid endpointValue10629_valid endpointPass10628_10
theorem atomReplay10628 : Numerics.SpanFeatureBounds (atomOwner ⟨10628,by decide⟩) (atomSpan ⟨10628,by decide⟩) (atomLeft ⟨10628,by decide⟩) (atomRight ⟨10628,by decide⟩) := by
  have hs : atomSpan ⟨10628,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10628,by decide⟩ = (⟨7601473,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10628,by decide⟩ = (⟨230637593,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10628_0_0j0
  · exact n10628_0_0j1
  · exact n10628_0_0j2
  · exact n10628_0_0j3
  · exact n10628_0_0j4
  · exact n10628_0_0j5
  · exact n10628_0_0j6
  · exact n10628_0_0j7
  · exact n10628_0_0j8
  · exact n10628_0_0j9
  · exact n10628_0_0j10
private theorem n10629_0_0j0 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t0
private theorem n10629_0_0j1 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t1
private theorem n10629_0_0j2 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t2
private theorem n10629_0_0j3 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t3
private theorem n10629_0_0j5 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t5
private theorem n10629_0_0j6 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10629_0_0v (fun _ => activeSpan137) n10629_0_0t6
private theorem n10629_0_0j7 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t7
private theorem n10629_0_0j8 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t8
private theorem n10629_0_0j9 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10629_0_0v (by simp) n10629_0_0t9
private theorem n10629_0_0j4 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10629_valid endpointValue10630_valid endpointPass10629_4
private theorem n10629_0_0j10 : SpanFeatureComponent (atomOwner ⟨10629,by decide⟩) 137 (⟨230637593,335544320,by decide,by decide⟩ : ℚ) (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10629_valid endpointValue10630_valid endpointPass10629_10
theorem atomReplay10629 : Numerics.SpanFeatureBounds (atomOwner ⟨10629,by decide⟩) (atomSpan ⟨10629,by decide⟩) (atomLeft ⟨10629,by decide⟩) (atomRight ⟨10629,by decide⟩) := by
  have hs : atomSpan ⟨10629,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10629,by decide⟩ = (⟨230637593,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10629,by decide⟩ = (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10629_0_0j0
  · exact n10629_0_0j1
  · exact n10629_0_0j2
  · exact n10629_0_0j3
  · exact n10629_0_0j4
  · exact n10629_0_0j5
  · exact n10629_0_0j6
  · exact n10629_0_0j7
  · exact n10629_0_0j8
  · exact n10629_0_0j9
  · exact n10629_0_0j10
private theorem n10630_0_0j0 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t0
private theorem n10630_0_0j1 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t1
private theorem n10630_0_0j2 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t2
private theorem n10630_0_0j3 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t3
private theorem n10630_0_0j5 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t5
private theorem n10630_0_0j6 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10630_0_0v (fun _ => activeSpan137) n10630_0_0t6
private theorem n10630_0_0j7 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t7
private theorem n10630_0_0j8 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t8
private theorem n10630_0_0j9 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10630_0_0v (by simp) n10630_0_0t9
private theorem n10630_0_0j4 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10630_valid endpointValue10631_valid endpointPass10630_4
private theorem n10630_0_0j10 : SpanFeatureComponent (atomOwner ⟨10630,by decide⟩) 137 (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10630_valid endpointValue10631_valid endpointPass10630_10
theorem atomReplay10630 : Numerics.SpanFeatureBounds (atomOwner ⟨10630,by decide⟩) (atomSpan ⟨10630,by decide⟩) (atomLeft ⟨10630,by decide⟩) (atomRight ⟨10630,by decide⟩) := by
  have hs : atomSpan ⟨10630,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10630,by decide⟩ = (⟨3892064599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10630,by decide⟩ = (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10630_0_0j0
  · exact n10630_0_0j1
  · exact n10630_0_0j2
  · exact n10630_0_0j3
  · exact n10630_0_0j4
  · exact n10630_0_0j5
  · exact n10630_0_0j6
  · exact n10630_0_0j7
  · exact n10630_0_0j8
  · exact n10630_0_0j9
  · exact n10630_0_0j10
private theorem n10631_0_0j0 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t0
private theorem n10631_0_0j1 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t1
private theorem n10631_0_0j2 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t2
private theorem n10631_0_0j3 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t3
private theorem n10631_0_0j5 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t5
private theorem n10631_0_0j6 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10631_0_0v (fun _ => activeSpan137) n10631_0_0t6
private theorem n10631_0_0j7 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t7
private theorem n10631_0_0j8 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t8
private theorem n10631_0_0j9 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10631_0_0v (by simp) n10631_0_0t9
private theorem n10631_0_0j4 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10631_valid endpointValue10632_valid endpointPass10631_4
private theorem n10631_0_0j10 : SpanFeatureComponent (atomOwner ⟨10631,by decide⟩) 137 (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) (⟨18019329,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10631_valid endpointValue10632_valid endpointPass10631_10
theorem atomReplay10631 : Numerics.SpanFeatureBounds (atomOwner ⟨10631,by decide⟩) (atomSpan ⟨10631,by decide⟩) (atomLeft ⟨10631,by decide⟩) (atomRight ⟨10631,by decide⟩) := by
  have hs : atomSpan ⟨10631,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10631,by decide⟩ = (⟨31136958613,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10631,by decide⟩ = (⟨18019329,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10631_0_0j0
  · exact n10631_0_0j1
  · exact n10631_0_0j2
  · exact n10631_0_0j3
  · exact n10631_0_0j4
  · exact n10631_0_0j5
  · exact n10631_0_0j6
  · exact n10631_0_0j7
  · exact n10631_0_0j8
  · exact n10631_0_0j9
  · exact n10631_0_0j10
private theorem n10632_0_0j0 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t0
private theorem n10632_0_0j1 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t1
private theorem n10632_0_0j2 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t2
private theorem n10632_0_0j3 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t3
private theorem n10632_0_0j5 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t5
private theorem n10632_0_0j6 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10632_0_0v (fun _ => activeSpan137) n10632_0_0t6
private theorem n10632_0_0j7 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t7
private theorem n10632_0_0j8 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t8
private theorem n10632_0_0j9 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10632_0_0v (by simp) n10632_0_0t9
private theorem n10632_0_0j4 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10632_valid endpointValue10633_valid endpointPass10632_4
private theorem n10632_0_0j10 : SpanFeatureComponent (atomOwner ⟨10632,by decide⟩) 137 (⟨18019329,26214400,by decide,by decide⟩ : ℚ) (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10632_valid endpointValue10633_valid endpointPass10632_10
theorem atomReplay10632 : Numerics.SpanFeatureBounds (atomOwner ⟨10632,by decide⟩) (atomSpan ⟨10632,by decide⟩) (atomLeft ⟨10632,by decide⟩) (atomRight ⟨10632,by decide⟩) := by
  have hs : atomSpan ⟨10632,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10632,by decide⟩ = (⟨18019329,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10632,by decide⟩ = (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10632_0_0j0
  · exact n10632_0_0j1
  · exact n10632_0_0j2
  · exact n10632_0_0j3
  · exact n10632_0_0j4
  · exact n10632_0_0j5
  · exact n10632_0_0j6
  · exact n10632_0_0j7
  · exact n10632_0_0j8
  · exact n10632_0_0j9
  · exact n10632_0_0j10
private theorem n10633_0_0j0 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t0
private theorem n10633_0_0j1 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t1
private theorem n10633_0_0j2 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t2
private theorem n10633_0_0j3 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t3
private theorem n10633_0_0j5 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t5
private theorem n10633_0_0j6 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10633_0_0v (fun _ => activeSpan137) n10633_0_0t6
private theorem n10633_0_0j7 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t7
private theorem n10633_0_0j8 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t8
private theorem n10633_0_0j9 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10633_0_0v (by simp) n10633_0_0t9
private theorem n10633_0_0j4 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10633_valid endpointValue10634_valid endpointPass10633_4
private theorem n10633_0_0j10 : SpanFeatureComponent (atomOwner ⟨10633,by decide⟩) 137 (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10633_valid endpointValue10634_valid endpointPass10633_10
theorem atomReplay10633 : Numerics.SpanFeatureBounds (atomOwner ⟨10633,by decide⟩) (atomSpan ⟨10633,by decide⟩) (atomLeft ⟨10633,by decide⟩) (atomRight ⟨10633,by decide⟩) := by
  have hs : atomSpan ⟨10633,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10633,by decide⟩ = (⟨31137842483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10633,by decide⟩ = (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10633_0_0j0
  · exact n10633_0_0j1
  · exact n10633_0_0j2
  · exact n10633_0_0j3
  · exact n10633_0_0j4
  · exact n10633_0_0j5
  · exact n10633_0_0j6
  · exact n10633_0_0j7
  · exact n10633_0_0j8
  · exact n10633_0_0j9
  · exact n10633_0_0j10
private theorem n10634_0_0j0 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t0
private theorem n10634_0_0j1 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t1
private theorem n10634_0_0j2 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t2
private theorem n10634_0_0j3 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t3
private theorem n10634_0_0j5 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t5
private theorem n10634_0_0j6 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10634_0_0v (fun _ => activeSpan137) n10634_0_0t6
private theorem n10634_0_0j7 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t7
private theorem n10634_0_0j8 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t8
private theorem n10634_0_0j9 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10634_0_0v (by simp) n10634_0_0t9
private theorem n10634_0_0j4 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10634_valid endpointValue10635_valid endpointPass10634_4
private theorem n10634_0_0j10 : SpanFeatureComponent (atomOwner ⟨10634,by decide⟩) 137 (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10634_valid endpointValue10635_valid endpointPass10634_10
theorem atomReplay10634 : Numerics.SpanFeatureBounds (atomOwner ⟨10634,by decide⟩) (atomSpan ⟨10634,by decide⟩) (atomLeft ⟨10634,by decide⟩) (atomRight ⟨10634,by decide⟩) := by
  have hs : atomSpan ⟨10634,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10634,by decide⟩ = (⟨778457113,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10634,by decide⟩ = (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10634_0_0j0
  · exact n10634_0_0j1
  · exact n10634_0_0j2
  · exact n10634_0_0j3
  · exact n10634_0_0j4
  · exact n10634_0_0j5
  · exact n10634_0_0j6
  · exact n10634_0_0j7
  · exact n10634_0_0j8
  · exact n10634_0_0j9
  · exact n10634_0_0j10
private theorem n10635_0_0j0 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t0
private theorem n10635_0_0j1 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t1
private theorem n10635_0_0j2 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t2
private theorem n10635_0_0j3 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t3
private theorem n10635_0_0j5 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t5
private theorem n10635_0_0j6 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10635_0_0v (fun _ => activeSpan137) n10635_0_0t6
private theorem n10635_0_0j7 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t7
private theorem n10635_0_0j8 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t8
private theorem n10635_0_0j9 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10635_0_0v (by simp) n10635_0_0t9
private theorem n10635_0_0j4 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10635_valid endpointValue10636_valid endpointPass10635_4
private theorem n10635_0_0j10 : SpanFeatureComponent (atomOwner ⟨10635,by decide⟩) 137 (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) (⟨60818689,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10635_valid endpointValue10636_valid endpointPass10635_10
theorem atomReplay10635 : Numerics.SpanFeatureBounds (atomOwner ⟨10635,by decide⟩) (atomSpan ⟨10635,by decide⟩) (atomLeft ⟨10635,by decide⟩) (atomRight ⟨10635,by decide⟩) := by
  have hs : atomSpan ⟨10635,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10635,by decide⟩ = (⟨1153286171,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10635,by decide⟩ = (⟨60818689,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10635_0_0j0
  · exact n10635_0_0j1
  · exact n10635_0_0j2
  · exact n10635_0_0j3
  · exact n10635_0_0j4
  · exact n10635_0_0j5
  · exact n10635_0_0j6
  · exact n10635_0_0j7
  · exact n10635_0_0j8
  · exact n10635_0_0j9
  · exact n10635_0_0j10
private theorem n10636_0_0j0 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t0
private theorem n10636_0_0j1 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t1
private theorem n10636_0_0j2 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t2
private theorem n10636_0_0j3 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t3
private theorem n10636_0_0j5 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t5
private theorem n10636_0_0j6 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10636_0_0v (fun _ => activeSpan137) n10636_0_0t6
private theorem n10636_0_0j7 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t7
private theorem n10636_0_0j8 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t8
private theorem n10636_0_0j9 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10636_0_0v (by simp) n10636_0_0t9
private theorem n10636_0_0j4 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10636_valid endpointValue10637_valid endpointPass10636_4
private theorem n10636_0_0j10 : SpanFeatureComponent (atomOwner ⟨10636,by decide⟩) 137 (⟨60818689,88473600,by decide,by decide⟩ : ℚ) (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10636_valid endpointValue10637_valid endpointPass10636_10
theorem atomReplay10636 : Numerics.SpanFeatureBounds (atomOwner ⟨10636,by decide⟩) (atomSpan ⟨10636,by decide⟩) (atomLeft ⟨10636,by decide⟩) (atomRight ⟨10636,by decide⟩) := by
  have hs : atomSpan ⟨10636,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10636,by decide⟩ = (⟨60818689,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10636,by decide⟩ = (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10636_0_0j0
  · exact n10636_0_0j1
  · exact n10636_0_0j2
  · exact n10636_0_0j3
  · exact n10636_0_0j4
  · exact n10636_0_0j5
  · exact n10636_0_0j6
  · exact n10636_0_0j7
  · exact n10636_0_0j8
  · exact n10636_0_0j9
  · exact n10636_0_0j10
private theorem n10637_0_0j0 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t0
private theorem n10637_0_0j1 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t1
private theorem n10637_0_0j2 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t2
private theorem n10637_0_0j3 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t3
private theorem n10637_0_0j5 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t5
private theorem n10637_0_0j6 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10637_0_0v (fun _ => activeSpan137) n10637_0_0t6
private theorem n10637_0_0j7 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t7
private theorem n10637_0_0j8 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t8
private theorem n10637_0_0j9 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10637_0_0v (by simp) n10637_0_0t9
private theorem n10637_0_0j4 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10637_valid endpointValue10638_valid endpointPass10637_4
private theorem n10637_0_0j10 : SpanFeatureComponent (atomOwner ⟨10637,by decide⟩) 137 (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) (⟨144166913,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10637_valid endpointValue10638_valid endpointPass10637_10
theorem atomReplay10637 : Numerics.SpanFeatureBounds (atomOwner ⟨10637,by decide⟩) (atomSpan ⟨10637,by decide⟩) (atomLeft ⟨10637,by decide⟩) (atomRight ⟨10637,by decide⟩) := by
  have hs : atomSpan ⟨10637,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10637,by decide⟩ = (⟨31139610967,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10637,by decide⟩ = (⟨144166913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10637_0_0j0
  · exact n10637_0_0j1
  · exact n10637_0_0j2
  · exact n10637_0_0j3
  · exact n10637_0_0j4
  · exact n10637_0_0j5
  · exact n10637_0_0j6
  · exact n10637_0_0j7
  · exact n10637_0_0j8
  · exact n10637_0_0j9
  · exact n10637_0_0j10
private theorem n10638_0_0j0 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t0
private theorem n10638_0_0j1 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t1
private theorem n10638_0_0j2 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t2
private theorem n10638_0_0j3 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t3
private theorem n10638_0_0j5 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t5
private theorem n10638_0_0j6 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10638_0_0v (fun _ => activeSpan137) n10638_0_0t6
private theorem n10638_0_0j7 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t7
private theorem n10638_0_0j8 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t8
private theorem n10638_0_0j9 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10638_0_0v (by simp) n10638_0_0t9
private theorem n10638_0_0j4 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10638_valid endpointValue10639_valid endpointPass10638_4
private theorem n10638_0_0j10 : SpanFeatureComponent (atomOwner ⟨10638,by decide⟩) 137 (⟨144166913,209715200,by decide,by decide⟩ : ℚ) (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10638_valid endpointValue10639_valid endpointPass10638_10
theorem atomReplay10638 : Numerics.SpanFeatureBounds (atomOwner ⟨10638,by decide⟩) (atomSpan ⟨10638,by decide⟩) (atomLeft ⟨10638,by decide⟩) (atomRight ⟨10638,by decide⟩) := by
  have hs : atomSpan ⟨10638,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10638,by decide⟩ = (⟨144166913,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10638,by decide⟩ = (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10638_0_0j0
  · exact n10638_0_0j1
  · exact n10638_0_0j2
  · exact n10638_0_0j3
  · exact n10638_0_0j4
  · exact n10638_0_0j5
  · exact n10638_0_0j6
  · exact n10638_0_0j7
  · exact n10638_0_0j8
  · exact n10638_0_0j9
  · exact n10638_0_0j10
private theorem n10639_0_0j0 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t0
private theorem n10639_0_0j1 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t1
private theorem n10639_0_0j2 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t2
private theorem n10639_0_0j3 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t3
private theorem n10639_0_0j5 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t5
private theorem n10639_0_0j6 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10639_0_0v (fun _ => activeSpan137) n10639_0_0t6
private theorem n10639_0_0j7 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t7
private theorem n10639_0_0j8 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t8
private theorem n10639_0_0j9 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10639_0_0v (by simp) n10639_0_0t9
private theorem n10639_0_0j4 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10639_valid endpointValue10640_valid endpointPass10639_4
private theorem n10639_0_0j10 : SpanFeatureComponent (atomOwner ⟨10639,by decide⟩) 137 (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) (⟨486577153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10639_valid endpointValue10640_valid endpointPass10639_10
theorem atomReplay10639 : Numerics.SpanFeatureBounds (atomOwner ⟨10639,by decide⟩) (atomSpan ⟨10639,by decide⟩) (atomLeft ⟨10639,by decide⟩) (atomRight ⟨10639,by decide⟩) := by
  have hs : atomSpan ⟨10639,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10639,by decide⟩ = (⟨6228099097,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10639,by decide⟩ = (⟨486577153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10639_0_0j0
  · exact n10639_0_0j1
  · exact n10639_0_0j2
  · exact n10639_0_0j3
  · exact n10639_0_0j4
  · exact n10639_0_0j5
  · exact n10639_0_0j6
  · exact n10639_0_0j7
  · exact n10639_0_0j8
  · exact n10639_0_0j9
  · exact n10639_0_0j10
private theorem n10640_0_0j0 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t0
private theorem n10640_0_0j1 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t1
private theorem n10640_0_0j2 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t2
private theorem n10640_0_0j3 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t3
private theorem n10640_0_0j5 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t5
private theorem n10640_0_0j6 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10640_0_0v (fun _ => activeSpan137) n10640_0_0t6
private theorem n10640_0_0j7 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t7
private theorem n10640_0_0j8 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t8
private theorem n10640_0_0j9 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10640_0_0v (by simp) n10640_0_0t9
private theorem n10640_0_0j4 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10640_valid endpointValue10641_valid endpointPass10640_4
private theorem n10640_0_0j10 : SpanFeatureComponent (atomOwner ⟨10640,by decide⟩) 137 (⟨486577153,707788800,by decide,by decide⟩ : ℚ) (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10640_valid endpointValue10641_valid endpointPass10640_10
theorem atomReplay10640 : Numerics.SpanFeatureBounds (atomOwner ⟨10640,by decide⟩) (atomSpan ⟨10640,by decide⟩) (atomLeft ⟨10640,by decide⟩) (atomRight ⟨10640,by decide⟩) := by
  have hs : atomSpan ⟨10640,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10640,by decide⟩ = (⟨486577153,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10640,by decide⟩ = (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10640_0_0j0
  · exact n10640_0_0j1
  · exact n10640_0_0j2
  · exact n10640_0_0j3
  · exact n10640_0_0j4
  · exact n10640_0_0j5
  · exact n10640_0_0j6
  · exact n10640_0_0j7
  · exact n10640_0_0j8
  · exact n10640_0_0j9
  · exact n10640_0_0j10
private theorem n10641_0_0j0 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t0
private theorem n10641_0_0j1 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t1
private theorem n10641_0_0j2 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t2
private theorem n10641_0_0j3 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t3
private theorem n10641_0_0j5 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t5
private theorem n10641_0_0j6 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10641_0_0v (fun _ => activeSpan137) n10641_0_0t6
private theorem n10641_0_0j7 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t7
private theorem n10641_0_0j8 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t8
private theorem n10641_0_0j9 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10641_0_0v (by simp) n10641_0_0t9
private theorem n10641_0_0j4 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10641_valid endpointValue10642_valid endpointPass10641_4
private theorem n10641_0_0j10 : SpanFeatureComponent (atomOwner ⟨10641,by decide⟩) 137 (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10641_valid endpointValue10642_valid endpointPass10641_10
theorem atomReplay10641 : Numerics.SpanFeatureBounds (atomOwner ⟨10641,by decide⟩) (atomSpan ⟨10641,by decide⟩) (atomLeft ⟨10641,by decide⟩) (atomRight ⟨10641,by decide⟩) := by
  have hs : atomSpan ⟨10641,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10641,by decide⟩ = (⟨1153384449,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10641,by decide⟩ = (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10641_0_0j0
  · exact n10641_0_0j1
  · exact n10641_0_0j2
  · exact n10641_0_0j3
  · exact n10641_0_0j4
  · exact n10641_0_0j5
  · exact n10641_0_0j6
  · exact n10641_0_0j7
  · exact n10641_0_0j8
  · exact n10641_0_0j9
  · exact n10641_0_0j10
private theorem n10642_0_0j0 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t0
private theorem n10642_0_0j1 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t1
private theorem n10642_0_0j2 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t2
private theorem n10642_0_0j3 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t3
private theorem n10642_0_0j5 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t5
private theorem n10642_0_0j6 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10642_0_0v (fun _ => activeSpan137) n10642_0_0t6
private theorem n10642_0_0j7 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t7
private theorem n10642_0_0j8 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t8
private theorem n10642_0_0j9 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10642_0_0v (by simp) n10642_0_0t9
private theorem n10642_0_0j4 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10642_valid endpointValue10643_valid endpointPass10642_4
private theorem n10642_0_0j10 : SpanFeatureComponent (atomOwner ⟨10642,by decide⟩) 137 (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10642_valid endpointValue10643_valid endpointPass10642_10
theorem atomReplay10642 : Numerics.SpanFeatureBounds (atomOwner ⟨10642,by decide⟩) (atomSpan ⟨10642,by decide⟩) (atomLeft ⟨10642,by decide⟩) (atomRight ⟨10642,by decide⟩) := by
  have hs : atomSpan ⟨10642,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10642,by decide⟩ = (⟨3892727809,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10642,by decide⟩ = (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10642_0_0j0
  · exact n10642_0_0j1
  · exact n10642_0_0j2
  · exact n10642_0_0j3
  · exact n10642_0_0j4
  · exact n10642_0_0j5
  · exact n10642_0_0j6
  · exact n10642_0_0j7
  · exact n10642_0_0j8
  · exact n10642_0_0j9
  · exact n10642_0_0j10
private theorem n10643_0_0j0 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t0
private theorem n10643_0_0j1 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t1
private theorem n10643_0_0j2 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t2
private theorem n10643_0_0j3 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t3
private theorem n10643_0_0j5 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t5
private theorem n10643_0_0j6 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10643_0_0v (fun _ => activeSpan137) n10643_0_0t6
private theorem n10643_0_0j7 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t7
private theorem n10643_0_0j8 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t8
private theorem n10643_0_0j9 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10643_0_0v (by simp) n10643_0_0t9
private theorem n10643_0_0j4 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10643_valid endpointValue10644_valid endpointPass10643_4
private theorem n10643_0_0j10 : SpanFeatureComponent (atomOwner ⟨10643,by decide⟩) 137 (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) (⟨11,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10643_valid endpointValue10644_valid endpointPass10643_10
theorem atomReplay10643 : Numerics.SpanFeatureBounds (atomOwner ⟨10643,by decide⟩) (atomSpan ⟨10643,by decide⟩) (atomLeft ⟨10643,by decide⟩) (atomRight ⟨10643,by decide⟩) := by
  have hs : atomSpan ⟨10643,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10643,by decide⟩ = (⟨31142264833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10643,by decide⟩ = (⟨11,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10643_0_0j0
  · exact n10643_0_0j1
  · exact n10643_0_0j2
  · exact n10643_0_0j3
  · exact n10643_0_0j4
  · exact n10643_0_0j5
  · exact n10643_0_0j6
  · exact n10643_0_0j7
  · exact n10643_0_0j8
  · exact n10643_0_0j9
  · exact n10643_0_0j10
private theorem n10644_0_0j0 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t0
private theorem n10644_0_0j1 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t1
private theorem n10644_0_0j2 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t2
private theorem n10644_0_0j3 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t3
private theorem n10644_0_0j5 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t5
private theorem n10644_0_0j6 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10644_0_0v (fun _ => activeSpan137) n10644_0_0t6
private theorem n10644_0_0j7 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t7
private theorem n10644_0_0j8 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t8
private theorem n10644_0_0j9 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10644_0_0v (by simp) n10644_0_0t9
private theorem n10644_0_0j4 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10644_valid endpointValue10645_valid endpointPass10644_4
private theorem n10644_0_0j10 : SpanFeatureComponent (atomOwner ⟨10644,by decide⟩) 137 (⟨11,16,by decide,by decide⟩ : ℚ) (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10644_valid endpointValue10645_valid endpointPass10644_10
theorem atomReplay10644 : Numerics.SpanFeatureBounds (atomOwner ⟨10644,by decide⟩) (atomSpan ⟨10644,by decide⟩) (atomLeft ⟨10644,by decide⟩) (atomRight ⟨10644,by decide⟩) := by
  have hs : atomSpan ⟨10644,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10644,by decide⟩ = (⟨11,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10644,by decide⟩ = (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10644_0_0j0
  · exact n10644_0_0j1
  · exact n10644_0_0j2
  · exact n10644_0_0j3
  · exact n10644_0_0j4
  · exact n10644_0_0j5
  · exact n10644_0_0j6
  · exact n10644_0_0j7
  · exact n10644_0_0j8
  · exact n10644_0_0j9
  · exact n10644_0_0j10
private theorem n10645_0_0j0 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t0
private theorem n10645_0_0j1 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t1
private theorem n10645_0_0j2 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t2
private theorem n10645_0_0j3 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t3
private theorem n10645_0_0j5 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t5
private theorem n10645_0_0j6 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10645_0_0v (fun _ => activeSpan137) n10645_0_0t6
private theorem n10645_0_0j7 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t7
private theorem n10645_0_0j8 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t8
private theorem n10645_0_0j9 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10645_0_0v (by simp) n10645_0_0t9
private theorem n10645_0_0j4 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10645_valid endpointValue10646_valid endpointPass10645_4
private theorem n10645_0_0j10 : SpanFeatureComponent (atomOwner ⟨10645,by decide⟩) 137 (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10645_valid endpointValue10646_valid endpointPass10645_10
theorem atomReplay10645 : Numerics.SpanFeatureBounds (atomOwner ⟨10645,by decide⟩) (atomSpan ⟨10645,by decide⟩) (atomLeft ⟨10645,by decide⟩) (atomRight ⟨10645,by decide⟩) := by
  have hs : atomSpan ⟨10645,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10645,by decide⟩ = (⟨31143149567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10645,by decide⟩ = (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10645_0_0j0
  · exact n10645_0_0j1
  · exact n10645_0_0j2
  · exact n10645_0_0j3
  · exact n10645_0_0j4
  · exact n10645_0_0j5
  · exact n10645_0_0j6
  · exact n10645_0_0j7
  · exact n10645_0_0j8
  · exact n10645_0_0j9
  · exact n10645_0_0j10
private theorem n10646_0_0j0 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t0
private theorem n10646_0_0j1 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t1
private theorem n10646_0_0j2 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t2
private theorem n10646_0_0j3 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t3
private theorem n10646_0_0j5 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t5
private theorem n10646_0_0j6 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10646_0_0v (fun _ => activeSpan137) n10646_0_0t6
private theorem n10646_0_0j7 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t7
private theorem n10646_0_0j8 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t8
private theorem n10646_0_0j9 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10646_0_0v (by simp) n10646_0_0t9
private theorem n10646_0_0j4 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10646_valid endpointValue10647_valid endpointPass10646_4
private theorem n10646_0_0j10 : SpanFeatureComponent (atomOwner ⟨10646,by decide⟩) 137 (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10646_valid endpointValue10647_valid endpointPass10646_10
theorem atomReplay10646 : Numerics.SpanFeatureBounds (atomOwner ⟨10646,by decide⟩) (atomSpan ⟨10646,by decide⟩) (atomLeft ⟨10646,by decide⟩) (atomRight ⟨10646,by decide⟩) := by
  have hs : atomSpan ⟨10646,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10646,by decide⟩ = (⟨3892948991,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10646,by decide⟩ = (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10646_0_0j0
  · exact n10646_0_0j1
  · exact n10646_0_0j2
  · exact n10646_0_0j3
  · exact n10646_0_0j4
  · exact n10646_0_0j5
  · exact n10646_0_0j6
  · exact n10646_0_0j7
  · exact n10646_0_0j8
  · exact n10646_0_0j9
  · exact n10646_0_0j10
private theorem n10647_0_0j0 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t0
private theorem n10647_0_0j1 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t1
private theorem n10647_0_0j2 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t2
private theorem n10647_0_0j3 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t3
private theorem n10647_0_0j5 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t5
private theorem n10647_0_0j6 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10647_0_0v (fun _ => activeSpan137) n10647_0_0t6
private theorem n10647_0_0j7 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t7
private theorem n10647_0_0j8 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t8
private theorem n10647_0_0j9 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10647_0_0v (by simp) n10647_0_0t9
private theorem n10647_0_0j4 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10647_valid endpointValue10648_valid endpointPass10647_4
private theorem n10647_0_0j10 : SpanFeatureComponent (atomOwner ⟨10647,by decide⟩) 137 (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) (⟨486632447,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10647_valid endpointValue10648_valid endpointPass10647_10
theorem atomReplay10647 : Numerics.SpanFeatureBounds (atomOwner ⟨10647,by decide⟩) (atomSpan ⟨10647,by decide⟩) (atomLeft ⟨10647,by decide⟩) (atomRight ⟨10647,by decide⟩) := by
  have hs : atomSpan ⟨10647,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10647,by decide⟩ = (⟨1153482751,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10647,by decide⟩ = (⟨486632447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10647_0_0j0
  · exact n10647_0_0j1
  · exact n10647_0_0j2
  · exact n10647_0_0j3
  · exact n10647_0_0j4
  · exact n10647_0_0j5
  · exact n10647_0_0j6
  · exact n10647_0_0j7
  · exact n10647_0_0j8
  · exact n10647_0_0j9
  · exact n10647_0_0j10
private theorem n10648_0_0j0 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t0
private theorem n10648_0_0j1 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t1
private theorem n10648_0_0j2 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t2
private theorem n10648_0_0j3 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t3
private theorem n10648_0_0j5 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t5
private theorem n10648_0_0j6 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10648_0_0v (fun _ => activeSpan137) n10648_0_0t6
private theorem n10648_0_0j7 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t7
private theorem n10648_0_0j8 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t8
private theorem n10648_0_0j9 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10648_0_0v (by simp) n10648_0_0t9
private theorem n10648_0_0j4 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10648_valid endpointValue10649_valid endpointPass10648_4
private theorem n10648_0_0j10 : SpanFeatureComponent (atomOwner ⟨10648,by decide⟩) 137 (⟨486632447,707788800,by decide,by decide⟩ : ℚ) (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10648_valid endpointValue10649_valid endpointPass10648_10
theorem atomReplay10648 : Numerics.SpanFeatureBounds (atomOwner ⟨10648,by decide⟩) (atomSpan ⟨10648,by decide⟩) (atomLeft ⟨10648,by decide⟩) (atomRight ⟨10648,by decide⟩) := by
  have hs : atomSpan ⟨10648,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10648,by decide⟩ = (⟨486632447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10648,by decide⟩ = (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10648_0_0j0
  · exact n10648_0_0j1
  · exact n10648_0_0j2
  · exact n10648_0_0j3
  · exact n10648_0_0j4
  · exact n10648_0_0j5
  · exact n10648_0_0j6
  · exact n10648_0_0j7
  · exact n10648_0_0j8
  · exact n10648_0_0j9
  · exact n10648_0_0j10
private theorem n10649_0_0j0 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t0
private theorem n10649_0_0j1 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t1
private theorem n10649_0_0j2 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t2
private theorem n10649_0_0j3 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t3
private theorem n10649_0_0j5 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t5
private theorem n10649_0_0j6 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10649_0_0v (fun _ => activeSpan137) n10649_0_0t6
private theorem n10649_0_0j7 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t7
private theorem n10649_0_0j8 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t8
private theorem n10649_0_0j9 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10649_0_0v (by simp) n10649_0_0t9
private theorem n10649_0_0j4 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10649_valid endpointValue10650_valid endpointPass10649_4
private theorem n10649_0_0j10 : SpanFeatureComponent (atomOwner ⟨10649,by decide⟩) 137 (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) (⟨144191487,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10649_valid endpointValue10650_valid endpointPass10649_10
theorem atomReplay10649 : Numerics.SpanFeatureBounds (atomOwner ⟨10649,by decide⟩) (atomSpan ⟨10649,by decide⟩) (atomLeft ⟨10649,by decide⟩) (atomRight ⟨10649,by decide⟩) := by
  have hs : atomSpan ⟨10649,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10649,by decide⟩ = (⟨6228983783,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10649,by decide⟩ = (⟨144191487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10649_0_0j0
  · exact n10649_0_0j1
  · exact n10649_0_0j2
  · exact n10649_0_0j3
  · exact n10649_0_0j4
  · exact n10649_0_0j5
  · exact n10649_0_0j6
  · exact n10649_0_0j7
  · exact n10649_0_0j8
  · exact n10649_0_0j9
  · exact n10649_0_0j10
private theorem n10650_0_0j0 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t0
private theorem n10650_0_0j1 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t1
private theorem n10650_0_0j2 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t2
private theorem n10650_0_0j3 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t3
private theorem n10650_0_0j5 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t5
private theorem n10650_0_0j6 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10650_0_0v (fun _ => activeSpan137) n10650_0_0t6
private theorem n10650_0_0j7 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t7
private theorem n10650_0_0j8 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t8
private theorem n10650_0_0j9 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10650_0_0v (by simp) n10650_0_0t9
private theorem n10650_0_0j4 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10650_valid endpointValue10651_valid endpointPass10650_4
private theorem n10650_0_0j10 : SpanFeatureComponent (atomOwner ⟨10650,by decide⟩) 137 (⟨144191487,209715200,by decide,by decide⟩ : ℚ) (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10650_valid endpointValue10651_valid endpointPass10650_10
theorem atomReplay10650 : Numerics.SpanFeatureBounds (atomOwner ⟨10650,by decide⟩) (atomSpan ⟨10650,by decide⟩) (atomLeft ⟨10650,by decide⟩) (atomRight ⟨10650,by decide⟩) := by
  have hs : atomSpan ⟨10650,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10650,by decide⟩ = (⟨144191487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10650,by decide⟩ = (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10650_0_0j0
  · exact n10650_0_0j1
  · exact n10650_0_0j2
  · exact n10650_0_0j3
  · exact n10650_0_0j4
  · exact n10650_0_0j5
  · exact n10650_0_0j6
  · exact n10650_0_0j7
  · exact n10650_0_0j8
  · exact n10650_0_0j9
  · exact n10650_0_0j10
private theorem n10651_0_0j0 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t0
private theorem n10651_0_0j1 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t1
private theorem n10651_0_0j2 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t2
private theorem n10651_0_0j3 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t3
private theorem n10651_0_0j5 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t5
private theorem n10651_0_0j6 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10651_0_0v (fun _ => activeSpan137) n10651_0_0t6
private theorem n10651_0_0j7 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t7
private theorem n10651_0_0j8 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t8
private theorem n10651_0_0j9 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10651_0_0v (by simp) n10651_0_0t9
private theorem n10651_0_0j4 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10651_valid endpointValue10652_valid endpointPass10651_4
private theorem n10651_0_0j10 : SpanFeatureComponent (atomOwner ⟨10651,by decide⟩) 137 (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) (⟨60832511,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10651_valid endpointValue10652_valid endpointPass10651_10
theorem atomReplay10651 : Numerics.SpanFeatureBounds (atomOwner ⟨10651,by decide⟩) (atomSpan ⟨10651,by decide⟩) (atomLeft ⟨10651,by decide⟩) (atomRight ⟨10651,by decide⟩) := by
  have hs : atomSpan ⟨10651,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10651,by decide⟩ = (⟨31145803433,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10651,by decide⟩ = (⟨60832511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10651_0_0j0
  · exact n10651_0_0j1
  · exact n10651_0_0j2
  · exact n10651_0_0j3
  · exact n10651_0_0j4
  · exact n10651_0_0j5
  · exact n10651_0_0j6
  · exact n10651_0_0j7
  · exact n10651_0_0j8
  · exact n10651_0_0j9
  · exact n10651_0_0j10
private theorem n10652_0_0j0 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t0
private theorem n10652_0_0j1 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t1
private theorem n10652_0_0j2 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t2
private theorem n10652_0_0j3 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t3
private theorem n10652_0_0j5 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t5
private theorem n10652_0_0j6 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10652_0_0v (fun _ => activeSpan137) n10652_0_0t6
private theorem n10652_0_0j7 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t7
private theorem n10652_0_0j8 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t8
private theorem n10652_0_0j9 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10652_0_0v (by simp) n10652_0_0t9
private theorem n10652_0_0j4 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10652_valid endpointValue10653_valid endpointPass10652_4
private theorem n10652_0_0j10 : SpanFeatureComponent (atomOwner ⟨10652,by decide⟩) 137 (⟨60832511,88473600,by decide,by decide⟩ : ℚ) (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10652_valid endpointValue10653_valid endpointPass10652_10
theorem atomReplay10652 : Numerics.SpanFeatureBounds (atomOwner ⟨10652,by decide⟩) (atomSpan ⟨10652,by decide⟩) (atomLeft ⟨10652,by decide⟩) (atomRight ⟨10652,by decide⟩) := by
  have hs : atomSpan ⟨10652,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10652,by decide⟩ = (⟨60832511,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10652,by decide⟩ = (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10652_0_0j0
  · exact n10652_0_0j1
  · exact n10652_0_0j2
  · exact n10652_0_0j3
  · exact n10652_0_0j4
  · exact n10652_0_0j5
  · exact n10652_0_0j6
  · exact n10652_0_0j7
  · exact n10652_0_0j8
  · exact n10652_0_0j9
  · exact n10652_0_0j10
private theorem n10653_0_0j0 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t0
private theorem n10653_0_0j1 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t1
private theorem n10653_0_0j2 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t2
private theorem n10653_0_0j3 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t3
private theorem n10653_0_0j5 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t5
private theorem n10653_0_0j6 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10653_0_0v (fun _ => activeSpan137) n10653_0_0t6
private theorem n10653_0_0j7 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t7
private theorem n10653_0_0j8 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t8
private theorem n10653_0_0j9 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10653_0_0v (by simp) n10653_0_0t9
private theorem n10653_0_0j4 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10653_valid endpointValue10654_valid endpointPass10653_4
private theorem n10653_0_0j10 : SpanFeatureComponent (atomOwner ⟨10653,by decide⟩) 137 (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10653_valid endpointValue10654_valid endpointPass10653_10
theorem atomReplay10653 : Numerics.SpanFeatureBounds (atomOwner ⟨10653,by decide⟩) (atomSpan ⟨10653,by decide⟩) (atomLeft ⟨10653,by decide⟩) (atomRight ⟨10653,by decide⟩) := by
  have hs : atomSpan ⟨10653,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10653,by decide⟩ = (⟨1153581029,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10653,by decide⟩ = (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10653_0_0j0
  · exact n10653_0_0j1
  · exact n10653_0_0j2
  · exact n10653_0_0j3
  · exact n10653_0_0j4
  · exact n10653_0_0j5
  · exact n10653_0_0j6
  · exact n10653_0_0j7
  · exact n10653_0_0j8
  · exact n10653_0_0j9
  · exact n10653_0_0j10
private theorem n10654_0_0j0 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t0
private theorem n10654_0_0j1 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t1
private theorem n10654_0_0j2 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t2
private theorem n10654_0_0j3 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t3
private theorem n10654_0_0j5 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t5
private theorem n10654_0_0j6 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10654_0_0v (fun _ => activeSpan137) n10654_0_0t6
private theorem n10654_0_0j7 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t7
private theorem n10654_0_0j8 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t8
private theorem n10654_0_0j9 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10654_0_0v (by simp) n10654_0_0t9
private theorem n10654_0_0j4 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10654_valid endpointValue10655_valid endpointPass10654_4
private theorem n10654_0_0j10 : SpanFeatureComponent (atomOwner ⟨10654,by decide⟩) 137 (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10654_valid endpointValue10655_valid endpointPass10654_10
theorem atomReplay10654 : Numerics.SpanFeatureBounds (atomOwner ⟨10654,by decide⟩) (atomSpan ⟨10654,by decide⟩) (atomLeft ⟨10654,by decide⟩) (atomRight ⟨10654,by decide⟩) := by
  have hs : atomSpan ⟨10654,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10654,by decide⟩ = (⟨778678247,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10654,by decide⟩ = (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10654_0_0j0
  · exact n10654_0_0j1
  · exact n10654_0_0j2
  · exact n10654_0_0j3
  · exact n10654_0_0j4
  · exact n10654_0_0j5
  · exact n10654_0_0j6
  · exact n10654_0_0j7
  · exact n10654_0_0j8
  · exact n10654_0_0j9
  · exact n10654_0_0j10
private theorem n10655_0_0j0 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t0
private theorem n10655_0_0j1 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t1
private theorem n10655_0_0j2 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t2
private theorem n10655_0_0j3 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t3
private theorem n10655_0_0j5 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t5
private theorem n10655_0_0j6 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10655_0_0v (fun _ => activeSpan137) n10655_0_0t6
private theorem n10655_0_0j7 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t7
private theorem n10655_0_0j8 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t8
private theorem n10655_0_0j9 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10655_0_0v (by simp) n10655_0_0t9
private theorem n10655_0_0j4 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10655_valid endpointValue10656_valid endpointPass10655_4
private theorem n10655_0_0j10 : SpanFeatureComponent (atomOwner ⟨10655,by decide⟩) 137 (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) (⟨18025471,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10655_valid endpointValue10656_valid endpointPass10655_10
theorem atomReplay10655 : Numerics.SpanFeatureBounds (atomOwner ⟨10655,by decide⟩) (atomSpan ⟨10655,by decide⟩) (atomLeft ⟨10655,by decide⟩) (atomRight ⟨10655,by decide⟩) := by
  have hs : atomSpan ⟨10655,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10655,by decide⟩ = (⟨31147571917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10655,by decide⟩ = (⟨18025471,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10655_0_0j0
  · exact n10655_0_0j1
  · exact n10655_0_0j2
  · exact n10655_0_0j3
  · exact n10655_0_0j4
  · exact n10655_0_0j5
  · exact n10655_0_0j6
  · exact n10655_0_0j7
  · exact n10655_0_0j8
  · exact n10655_0_0j9
  · exact n10655_0_0j10

theorem replayPart332 : CoversIndices AtomReplayed 10624 10656 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10624 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10624
  · intro h
    exact atomReplay10625
  · intro h
    exact atomReplay10626
  · intro h
    exact atomReplay10627
  · intro h
    exact atomReplay10628
  · intro h
    exact atomReplay10629
  · intro h
    exact atomReplay10630
  · intro h
    exact atomReplay10631
  · intro h
    exact atomReplay10632
  · intro h
    exact atomReplay10633
  · intro h
    exact atomReplay10634
  · intro h
    exact atomReplay10635
  · intro h
    exact atomReplay10636
  · intro h
    exact atomReplay10637
  · intro h
    exact atomReplay10638
  · intro h
    exact atomReplay10639
  · intro h
    exact atomReplay10640
  · intro h
    exact atomReplay10641
  · intro h
    exact atomReplay10642
  · intro h
    exact atomReplay10643
  · intro h
    exact atomReplay10644
  · intro h
    exact atomReplay10645
  · intro h
    exact atomReplay10646
  · intro h
    exact atomReplay10647
  · intro h
    exact atomReplay10648
  · intro h
    exact atomReplay10649
  · intro h
    exact atomReplay10650
  · intro h
    exact atomReplay10651
  · intro h
    exact atomReplay10652
  · intro h
    exact atomReplay10653
  · intro h
    exact atomReplay10654
  · intro h
    exact atomReplay10655
end Frankl.CertificateFeature
