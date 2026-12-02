import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part238
import Frankl.CertificateFeatureReplay.Part236
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7616_0_0j0 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t0
private theorem n7616_0_0j1 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t1
private theorem n7616_0_0j2 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t2
private theorem n7616_0_0j3 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t3
private theorem n7616_0_0j5 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t5
private theorem n7616_0_0j6 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7616_0_0v (fun _ => activeSpan132) n7616_0_0t6
private theorem n7616_0_0j7 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t7
private theorem n7616_0_0j8 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t8
private theorem n7616_0_0j9 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7616_0_0v (by simp) n7616_0_0t9
private theorem n7616_0_0j4 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7616_valid endpointValue7617_valid endpointPass7616_4
private theorem n7616_0_0j10 : SpanFeatureComponent (atomOwner ⟨7616,by decide⟩) 132 (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) (⟨138778773,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7616_valid endpointValue7617_valid endpointPass7616_10
theorem atomReplay7616 : Numerics.SpanFeatureBounds (atomOwner ⟨7616,by decide⟩) (atomSpan ⟨7616,by decide⟩) (atomLeft ⟨7616,by decide⟩) (atomRight ⟨7616,by decide⟩) := by
  have hs : atomSpan ⟨7616,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7616,by decide⟩ = (⟨29975791087,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7616,by decide⟩ = (⟨138778773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7616_0_0j0
  · exact n7616_0_0j1
  · exact n7616_0_0j2
  · exact n7616_0_0j3
  · exact n7616_0_0j4
  · exact n7616_0_0j5
  · exact n7616_0_0j6
  · exact n7616_0_0j7
  · exact n7616_0_0j8
  · exact n7616_0_0j9
  · exact n7616_0_0j10
private theorem n7617_0_0j0 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t0
private theorem n7617_0_0j1 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t1
private theorem n7617_0_0j2 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t2
private theorem n7617_0_0j3 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t3
private theorem n7617_0_0j5 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t5
private theorem n7617_0_0j6 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7617_0_0v (fun _ => activeSpan132) n7617_0_0t6
private theorem n7617_0_0j7 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t7
private theorem n7617_0_0j8 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t8
private theorem n7617_0_0j9 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7617_0_0v (by simp) n7617_0_0t9
private theorem n7617_0_0j4 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7617_valid endpointValue7618_valid endpointPass7617_4
private theorem n7617_0_0j10 : SpanFeatureComponent (atomOwner ⟨7617,by decide⟩) 132 (⟨138778773,209715200,by decide,by decide⟩ : ℚ) (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7617_valid endpointValue7618_valid endpointPass7617_10
theorem atomReplay7617 : Numerics.SpanFeatureBounds (atomOwner ⟨7617,by decide⟩) (atomSpan ⟨7617,by decide⟩) (atomLeft ⟨7617,by decide⟩) (atomRight ⟨7617,by decide⟩) := by
  have hs : atomSpan ⟨7617,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7617,by decide⟩ = (⟨138778773,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7617,by decide⟩ = (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7617_0_0j0
  · exact n7617_0_0j1
  · exact n7617_0_0j2
  · exact n7617_0_0j3
  · exact n7617_0_0j4
  · exact n7617_0_0j5
  · exact n7617_0_0j6
  · exact n7617_0_0j7
  · exact n7617_0_0j8
  · exact n7617_0_0j9
  · exact n7617_0_0j10
private theorem n7618_0_0j0 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t0
private theorem n7618_0_0j1 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t1
private theorem n7618_0_0j2 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t2
private theorem n7618_0_0j3 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t3
private theorem n7618_0_0j5 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t5
private theorem n7618_0_0j6 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7618_0_0v (fun _ => activeSpan132) n7618_0_0t6
private theorem n7618_0_0j7 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t7
private theorem n7618_0_0j8 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t8
private theorem n7618_0_0j9 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7618_0_0v (by simp) n7618_0_0t9
private theorem n7618_0_0j4 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7618_valid endpointValue7619_valid endpointPass7618_4
private theorem n7618_0_0j10 : SpanFeatureComponent (atomOwner ⟨7618,by decide⟩) 132 (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) (⟨468391627,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7618_valid endpointValue7619_valid endpointPass7618_10
theorem atomReplay7618 : Numerics.SpanFeatureBounds (atomOwner ⟨7618,by decide⟩) (atomSpan ⟨7618,by decide⟩) (atomLeft ⟨7618,by decide⟩) (atomRight ⟨7618,by decide⟩) := by
  have hs : atomSpan ⟨7618,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7618,by decide⟩ = (⟨29976639317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7618,by decide⟩ = (⟨468391627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7618_0_0j0
  · exact n7618_0_0j1
  · exact n7618_0_0j2
  · exact n7618_0_0j3
  · exact n7618_0_0j4
  · exact n7618_0_0j5
  · exact n7618_0_0j6
  · exact n7618_0_0j7
  · exact n7618_0_0j8
  · exact n7618_0_0j9
  · exact n7618_0_0j10
private theorem n7619_0_0j0 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t0
private theorem n7619_0_0j1 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t1
private theorem n7619_0_0j2 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t2
private theorem n7619_0_0j3 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t3
private theorem n7619_0_0j5 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t5
private theorem n7619_0_0j6 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7619_0_0v (fun _ => activeSpan132) n7619_0_0t6
private theorem n7619_0_0j7 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t7
private theorem n7619_0_0j8 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t8
private theorem n7619_0_0j9 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7619_0_0v (by simp) n7619_0_0t9
private theorem n7619_0_0j4 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7619_valid endpointValue7620_valid endpointPass7619_4
private theorem n7619_0_0j10 : SpanFeatureComponent (atomOwner ⟨7619,by decide⟩) 132 (⟨468391627,707788800,by decide,by decide⟩ : ℚ) (⟨222055477,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7619_valid endpointValue7620_valid endpointPass7619_10
theorem atomReplay7619 : Numerics.SpanFeatureBounds (atomOwner ⟨7619,by decide⟩) (atomSpan ⟨7619,by decide⟩) (atomLeft ⟨7619,by decide⟩) (atomRight ⟨7619,by decide⟩) := by
  have hs : atomSpan ⟨7619,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7619,by decide⟩ = (⟨468391627,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7619,by decide⟩ = (⟨222055477,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7619_0_0j0
  · exact n7619_0_0j1
  · exact n7619_0_0j2
  · exact n7619_0_0j3
  · exact n7619_0_0j4
  · exact n7619_0_0j5
  · exact n7619_0_0j6
  · exact n7619_0_0j7
  · exact n7619_0_0j8
  · exact n7619_0_0j9
  · exact n7619_0_0j10
private theorem n7620_0_0j0 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t0
private theorem n7620_0_0j1 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t1
private theorem n7620_0_0j2 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t2
private theorem n7620_0_0j3 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t3
private theorem n7620_0_0j5 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t5
private theorem n7620_0_0j6 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7620_0_0v (fun _ => activeSpan132) n7620_0_0t6
private theorem n7620_0_0j7 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t7
private theorem n7620_0_0j8 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t8
private theorem n7620_0_0j9 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7620_0_0v (by simp) n7620_0_0t9
private theorem n7620_0_0j4 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7620_valid endpointValue7621_valid endpointPass7620_4
private theorem n7620_0_0j10 : SpanFeatureComponent (atomOwner ⟨7620,by decide⟩) 132 (⟨222055477,335544320,by decide,by decide⟩ : ℚ) (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7620_valid endpointValue7621_valid endpointPass7620_10
theorem atomReplay7620 : Numerics.SpanFeatureBounds (atomOwner ⟨7620,by decide⟩) (atomSpan ⟨7620,by decide⟩) (atomLeft ⟨7620,by decide⟩) (atomRight ⟨7620,by decide⟩) := by
  have hs : atomSpan ⟨7620,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7620,by decide⟩ = (⟨222055477,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7620,by decide⟩ = (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7620_0_0j0
  · exact n7620_0_0j1
  · exact n7620_0_0j2
  · exact n7620_0_0j3
  · exact n7620_0_0j4
  · exact n7620_0_0j5
  · exact n7620_0_0j6
  · exact n7620_0_0j7
  · exact n7620_0_0j8
  · exact n7620_0_0j9
  · exact n7620_0_0j10
private theorem n7621_0_0j0 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t0
private theorem n7621_0_0j1 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t1
private theorem n7621_0_0j2 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t2
private theorem n7621_0_0j3 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t3
private theorem n7621_0_0j5 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t5
private theorem n7621_0_0j6 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7621_0_0v (fun _ => activeSpan132) n7621_0_0t6
private theorem n7621_0_0j7 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t7
private theorem n7621_0_0j8 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t8
private theorem n7621_0_0j9 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7621_0_0v (by simp) n7621_0_0t9
private theorem n7621_0_0j4 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7621_valid endpointValue7622_valid endpointPass7621_4
private theorem n7621_0_0j10 : SpanFeatureComponent (atomOwner ⟨7621,by decide⟩) 132 (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7621_valid endpointValue7622_valid endpointPass7621_10
theorem atomReplay7621 : Numerics.SpanFeatureBounds (atomOwner ⟨7621,by decide⟩) (atomSpan ⟨7621,by decide⟩) (atomLeft ⟨7621,by decide⟩) (atomRight ⟨7621,by decide⟩) := by
  have hs : atomSpan ⟨7621,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7621,by decide⟩ = (⟨3747239389,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7621,by decide⟩ = (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7621_0_0j0
  · exact n7621_0_0j1
  · exact n7621_0_0j2
  · exact n7621_0_0j3
  · exact n7621_0_0j4
  · exact n7621_0_0j5
  · exact n7621_0_0j6
  · exact n7621_0_0j7
  · exact n7621_0_0j8
  · exact n7621_0_0j9
  · exact n7621_0_0j10
private theorem n7622_0_0j0 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t0
private theorem n7622_0_0j1 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t1
private theorem n7622_0_0j2 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t2
private theorem n7622_0_0j3 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t3
private theorem n7622_0_0j5 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t5
private theorem n7622_0_0j6 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7622_0_0v (fun _ => activeSpan132) n7622_0_0t6
private theorem n7622_0_0j7 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t7
private theorem n7622_0_0j8 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t8
private theorem n7622_0_0j9 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7622_0_0v (by simp) n7622_0_0t9
private theorem n7622_0_0j4 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7622_valid endpointValue7623_valid endpointPass7622_4
private theorem n7622_0_0j10 : SpanFeatureComponent (atomOwner ⟨7622,by decide⟩) 132 (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) (⟨2168603,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7622_valid endpointValue7623_valid endpointPass7622_10
theorem atomReplay7622 : Numerics.SpanFeatureBounds (atomOwner ⟨7622,by decide⟩) (atomSpan ⟨7622,by decide⟩) (atomLeft ⟨7622,by decide⟩) (atomRight ⟨7622,by decide⟩) := by
  have hs : atomSpan ⟨7622,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7622,by decide⟩ = (⟨29978341273,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7622,by decide⟩ = (⟨2168603,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7622_0_0j0
  · exact n7622_0_0j1
  · exact n7622_0_0j2
  · exact n7622_0_0j3
  · exact n7622_0_0j4
  · exact n7622_0_0j5
  · exact n7622_0_0j6
  · exact n7622_0_0j7
  · exact n7622_0_0j8
  · exact n7622_0_0j9
  · exact n7622_0_0j10
private theorem n7623_0_0j0 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t0
private theorem n7623_0_0j1 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t1
private theorem n7623_0_0j2 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t2
private theorem n7623_0_0j3 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t3
private theorem n7623_0_0j5 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t5
private theorem n7623_0_0j6 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7623_0_0v (fun _ => activeSpan132) n7623_0_0t6
private theorem n7623_0_0j7 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t7
private theorem n7623_0_0j8 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t8
private theorem n7623_0_0j9 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7623_0_0v (by simp) n7623_0_0t9
private theorem n7623_0_0j4 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7623_valid endpointValue7624_valid endpointPass7623_4
private theorem n7623_0_0j10 : SpanFeatureComponent (atomOwner ⟨7623,by decide⟩) 132 (⟨2168603,3276800,by decide,by decide⟩ : ℚ) (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7623_valid endpointValue7624_valid endpointPass7623_10
theorem atomReplay7623 : Numerics.SpanFeatureBounds (atomOwner ⟨7623,by decide⟩) (atomSpan ⟨7623,by decide⟩) (atomLeft ⟨7623,by decide⟩) (atomRight ⟨7623,by decide⟩) := by
  have hs : atomSpan ⟨7623,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7623,by decide⟩ = (⟨2168603,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7623,by decide⟩ = (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7623_0_0j0
  · exact n7623_0_0j1
  · exact n7623_0_0j2
  · exact n7623_0_0j3
  · exact n7623_0_0j4
  · exact n7623_0_0j5
  · exact n7623_0_0j6
  · exact n7623_0_0j7
  · exact n7623_0_0j8
  · exact n7623_0_0j9
  · exact n7623_0_0j10
private theorem n7624_0_0j0 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t0
private theorem n7624_0_0j1 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t1
private theorem n7624_0_0j2 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t2
private theorem n7624_0_0j3 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t3
private theorem n7624_0_0j5 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t5
private theorem n7624_0_0j6 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7624_0_0v (fun _ => activeSpan132) n7624_0_0t6
private theorem n7624_0_0j7 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t7
private theorem n7624_0_0j8 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t8
private theorem n7624_0_0j9 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7624_0_0v (by simp) n7624_0_0t9
private theorem n7624_0_0j4 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7624_valid endpointValue7625_valid endpointPass7624_4
private theorem n7624_0_0j10 : SpanFeatureComponent (atomOwner ⟨7624,by decide⟩) 132 (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7624_valid endpointValue7625_valid endpointPass7624_10
theorem atomReplay7624 : Numerics.SpanFeatureBounds (atomOwner ⟨7624,by decide⟩) (atomSpan ⟨7624,by decide⟩) (atomLeft ⟨7624,by decide⟩) (atomRight ⟨7624,by decide⟩) := by
  have hs : atomSpan ⟨7624,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7624,by decide⟩ = (⟨29979194903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7624,by decide⟩ = (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7624_0_0j0
  · exact n7624_0_0j1
  · exact n7624_0_0j2
  · exact n7624_0_0j3
  · exact n7624_0_0j4
  · exact n7624_0_0j5
  · exact n7624_0_0j6
  · exact n7624_0_0j7
  · exact n7624_0_0j8
  · exact n7624_0_0j9
  · exact n7624_0_0j10
private theorem n7625_0_0j0 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t0
private theorem n7625_0_0j1 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t1
private theorem n7625_0_0j2 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t2
private theorem n7625_0_0j3 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t3
private theorem n7625_0_0j5 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t5
private theorem n7625_0_0j6 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7625_0_0v (fun _ => activeSpan132) n7625_0_0t6
private theorem n7625_0_0j7 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t7
private theorem n7625_0_0j8 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t8
private theorem n7625_0_0j9 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7625_0_0v (by simp) n7625_0_0t9
private theorem n7625_0_0j4 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7625_valid endpointValue7626_valid endpointPass7625_4
private theorem n7625_0_0j10 : SpanFeatureComponent (atomOwner ⟨7625,by decide⟩) 132 (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7625_valid endpointValue7626_valid endpointPass7625_10
theorem atomReplay7625 : Numerics.SpanFeatureBounds (atomOwner ⟨7625,by decide⟩) (atomSpan ⟨7625,by decide⟩) (atomLeft ⟨7625,by decide⟩) (atomRight ⟨7625,by decide⟩) := by
  have hs : atomSpan ⟨7625,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7625,by decide⟩ = (⟨749490559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7625,by decide⟩ = (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7625_0_0j0
  · exact n7625_0_0j1
  · exact n7625_0_0j2
  · exact n7625_0_0j3
  · exact n7625_0_0j4
  · exact n7625_0_0j5
  · exact n7625_0_0j6
  · exact n7625_0_0j7
  · exact n7625_0_0j8
  · exact n7625_0_0j9
  · exact n7625_0_0j10
private theorem n7626_0_0j0 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t0
private theorem n7626_0_0j1 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t1
private theorem n7626_0_0j2 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t2
private theorem n7626_0_0j3 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t3
private theorem n7626_0_0j5 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t5
private theorem n7626_0_0j6 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7626_0_0v (fun _ => activeSpan132) n7626_0_0t6
private theorem n7626_0_0j7 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t7
private theorem n7626_0_0j8 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t8
private theorem n7626_0_0j9 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7626_0_0v (by simp) n7626_0_0t9
private theorem n7626_0_0j4 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7626_valid endpointValue7627_valid endpointPass7626_4
private theorem n7626_0_0j10 : SpanFeatureComponent (atomOwner ⟨7626,by decide⟩) 132 (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) (⟨468444977,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7626_valid endpointValue7627_valid endpointPass7626_10
theorem atomReplay7626 : Numerics.SpanFeatureBounds (atomOwner ⟨7626,by decide⟩) (atomSpan ⟨7626,by decide⟩) (atomLeft ⟨7626,by decide⟩) (atomRight ⟨7626,by decide⟩) := by
  have hs : atomSpan ⟨7626,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7626,by decide⟩ = (⟨1110372231,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7626,by decide⟩ = (⟨468444977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7626_0_0j0
  · exact n7626_0_0j1
  · exact n7626_0_0j2
  · exact n7626_0_0j3
  · exact n7626_0_0j4
  · exact n7626_0_0j5
  · exact n7626_0_0j6
  · exact n7626_0_0j7
  · exact n7626_0_0j8
  · exact n7626_0_0j9
  · exact n7626_0_0j10
private theorem n7627_0_0j0 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t0
private theorem n7627_0_0j1 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t1
private theorem n7627_0_0j2 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t2
private theorem n7627_0_0j3 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t3
private theorem n7627_0_0j5 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t5
private theorem n7627_0_0j6 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7627_0_0v (fun _ => activeSpan132) n7627_0_0t6
private theorem n7627_0_0j7 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t7
private theorem n7627_0_0j8 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t8
private theorem n7627_0_0j9 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7627_0_0v (by simp) n7627_0_0t9
private theorem n7627_0_0j4 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7627_valid endpointValue7628_valid endpointPass7627_4
private theorem n7627_0_0j10 : SpanFeatureComponent (atomOwner ⟨7627,by decide⟩) 132 (⟨468444977,707788800,by decide,by decide⟩ : ℚ) (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7627_valid endpointValue7628_valid endpointPass7627_10
theorem atomReplay7627 : Numerics.SpanFeatureBounds (atomOwner ⟨7627,by decide⟩) (atomSpan ⟨7627,by decide⟩) (atomLeft ⟨7627,by decide⟩) (atomRight ⟨7627,by decide⟩) := by
  have hs : atomSpan ⟨7627,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7627,by decide⟩ = (⟨468444977,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7627,by decide⟩ = (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7627_0_0j0
  · exact n7627_0_0j1
  · exact n7627_0_0j2
  · exact n7627_0_0j3
  · exact n7627_0_0j4
  · exact n7627_0_0j5
  · exact n7627_0_0j6
  · exact n7627_0_0j7
  · exact n7627_0_0j8
  · exact n7627_0_0j9
  · exact n7627_0_0j10
private theorem n7628_0_0j0 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t0
private theorem n7628_0_0j1 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t1
private theorem n7628_0_0j2 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t2
private theorem n7628_0_0j3 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t3
private theorem n7628_0_0j5 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t5
private theorem n7628_0_0j6 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7628_0_0v (fun _ => activeSpan132) n7628_0_0t6
private theorem n7628_0_0j7 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t7
private theorem n7628_0_0j8 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t8
private theorem n7628_0_0j9 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7628_0_0v (by simp) n7628_0_0t9
private theorem n7628_0_0j4 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7628_valid endpointValue7629_valid endpointPass7628_4
private theorem n7628_0_0j10 : SpanFeatureComponent (atomOwner ⟨7628,by decide⟩) 132 (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) (⟨138802483,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7628_valid endpointValue7629_valid endpointPass7628_10
theorem atomReplay7628 : Numerics.SpanFeatureBounds (atomOwner ⟨7628,by decide⟩) (atomSpan ⟨7628,by decide⟩) (atomLeft ⟨7628,by decide⟩) (atomRight ⟨7628,by decide⟩) := by
  have hs : atomSpan ⟨7628,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7628,by decide⟩ = (⟨29980907227,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7628,by decide⟩ = (⟨138802483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7628_0_0j0
  · exact n7628_0_0j1
  · exact n7628_0_0j2
  · exact n7628_0_0j3
  · exact n7628_0_0j4
  · exact n7628_0_0j5
  · exact n7628_0_0j6
  · exact n7628_0_0j7
  · exact n7628_0_0j8
  · exact n7628_0_0j9
  · exact n7628_0_0j10
private theorem n7629_0_0j0 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t0
private theorem n7629_0_0j1 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t1
private theorem n7629_0_0j2 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t2
private theorem n7629_0_0j3 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t3
private theorem n7629_0_0j5 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t5
private theorem n7629_0_0j6 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7629_0_0v (fun _ => activeSpan132) n7629_0_0t6
private theorem n7629_0_0j7 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t7
private theorem n7629_0_0j8 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t8
private theorem n7629_0_0j9 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7629_0_0v (by simp) n7629_0_0t9
private theorem n7629_0_0j4 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7629_valid endpointValue7630_valid endpointPass7629_4
private theorem n7629_0_0j10 : SpanFeatureComponent (atomOwner ⟨7629,by decide⟩) 132 (⟨138802483,209715200,by decide,by decide⟩ : ℚ) (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7629_valid endpointValue7630_valid endpointPass7629_10
theorem atomReplay7629 : Numerics.SpanFeatureBounds (atomOwner ⟨7629,by decide⟩) (atomSpan ⟨7629,by decide⟩) (atomLeft ⟨7629,by decide⟩) (atomRight ⟨7629,by decide⟩) := by
  have hs : atomSpan ⟨7629,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7629,by decide⟩ = (⟨138802483,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7629,by decide⟩ = (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7629_0_0j0
  · exact n7629_0_0j1
  · exact n7629_0_0j2
  · exact n7629_0_0j3
  · exact n7629_0_0j4
  · exact n7629_0_0j5
  · exact n7629_0_0j6
  · exact n7629_0_0j7
  · exact n7629_0_0j8
  · exact n7629_0_0j9
  · exact n7629_0_0j10
private theorem n7630_0_0j0 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t0
private theorem n7630_0_0j1 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t1
private theorem n7630_0_0j2 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t2
private theorem n7630_0_0j3 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t3
private theorem n7630_0_0j5 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t5
private theorem n7630_0_0j6 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7630_0_0v (fun _ => activeSpan132) n7630_0_0t6
private theorem n7630_0_0j7 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t7
private theorem n7630_0_0j8 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t8
private theorem n7630_0_0j9 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7630_0_0v (by simp) n7630_0_0t9
private theorem n7630_0_0j4 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7630_valid endpointValue7631_valid endpointPass7630_4
private theorem n7630_0_0j10 : SpanFeatureComponent (atomOwner ⟨7630,by decide⟩) 132 (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) (⟨114373,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7630_valid endpointValue7631_valid endpointPass7630_10
theorem atomReplay7630 : Numerics.SpanFeatureBounds (atomOwner ⟨7630,by decide⟩) (atomSpan ⟨7630,by decide⟩) (atomLeft ⟨7630,by decide⟩) (atomRight ⟨7630,by decide⟩) := by
  have hs : atomSpan ⟨7630,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7630,by decide⟩ = (⟨1199270633,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7630,by decide⟩ = (⟨114373,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7630_0_0j0
  · exact n7630_0_0j1
  · exact n7630_0_0j2
  · exact n7630_0_0j3
  · exact n7630_0_0j4
  · exact n7630_0_0j5
  · exact n7630_0_0j6
  · exact n7630_0_0j7
  · exact n7630_0_0j8
  · exact n7630_0_0j9
  · exact n7630_0_0j10
private theorem n7631_0_0j0 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t0
private theorem n7631_0_0j1 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t1
private theorem n7631_0_0j2 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t2
private theorem n7631_0_0j3 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t3
private theorem n7631_0_0j5 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t5
private theorem n7631_0_0j6 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7631_0_0v (fun _ => activeSpan132) n7631_0_0t6
private theorem n7631_0_0j7 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t7
private theorem n7631_0_0j8 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t8
private theorem n7631_0_0j9 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7631_0_0v (by simp) n7631_0_0t9
private theorem n7631_0_0j4 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7631_valid endpointValue7632_valid endpointPass7631_4
private theorem n7631_0_0j10 : SpanFeatureComponent (atomOwner ⟨7631,by decide⟩) 132 (⟨114373,172800,by decide,by decide⟩ : ℚ) (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7631_valid endpointValue7632_valid endpointPass7631_10
theorem atomReplay7631 : Numerics.SpanFeatureBounds (atomOwner ⟨7631,by decide⟩) (atomSpan ⟨7631,by decide⟩) (atomLeft ⟨7631,by decide⟩) (atomRight ⟨7631,by decide⟩) := by
  have hs : atomSpan ⟨7631,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7631,by decide⟩ = (⟨114373,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7631,by decide⟩ = (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7631_0_0j0
  · exact n7631_0_0j1
  · exact n7631_0_0j2
  · exact n7631_0_0j3
  · exact n7631_0_0j4
  · exact n7631_0_0j5
  · exact n7631_0_0j6
  · exact n7631_0_0j7
  · exact n7631_0_0j8
  · exact n7631_0_0j9
  · exact n7631_0_0j10
private theorem n7632_0_0j0 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t0
private theorem n7632_0_0j1 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t1
private theorem n7632_0_0j2 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t2
private theorem n7632_0_0j3 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t3
private theorem n7632_0_0j5 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t5
private theorem n7632_0_0j6 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7632_0_0v (fun _ => activeSpan132) n7632_0_0t6
private theorem n7632_0_0j7 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t7
private theorem n7632_0_0j8 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t8
private theorem n7632_0_0j9 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7632_0_0v (by simp) n7632_0_0t9
private theorem n7632_0_0j4 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7632_valid endpointValue7633_valid endpointPass7632_4
private theorem n7632_0_0j10 : SpanFeatureComponent (atomOwner ⟨7632,by decide⟩) 132 (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7632_valid endpointValue7633_valid endpointPass7632_10
theorem atomReplay7632 : Numerics.SpanFeatureBounds (atomOwner ⟨7632,by decide⟩) (atomSpan ⟨7632,by decide⟩) (atomLeft ⟨7632,by decide⟩) (atomRight ⟨7632,by decide⟩) := by
  have hs : atomSpan ⟨7632,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7632,by decide⟩ = (⟨1110467629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7632,by decide⟩ = (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7632_0_0j0
  · exact n7632_0_0j1
  · exact n7632_0_0j2
  · exact n7632_0_0j3
  · exact n7632_0_0j4
  · exact n7632_0_0j5
  · exact n7632_0_0j6
  · exact n7632_0_0j7
  · exact n7632_0_0j8
  · exact n7632_0_0j9
  · exact n7632_0_0j10
private theorem n7633_0_0j0 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t0
private theorem n7633_0_0j1 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t1
private theorem n7633_0_0j2 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t2
private theorem n7633_0_0j3 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t3
private theorem n7633_0_0j5 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t5
private theorem n7633_0_0j6 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7633_0_0v (fun _ => activeSpan132) n7633_0_0t6
private theorem n7633_0_0j7 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t7
private theorem n7633_0_0j8 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t8
private theorem n7633_0_0j9 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7633_0_0v (by simp) n7633_0_0t9
private theorem n7633_0_0j4 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7633_valid endpointValue7634_valid endpointPass7633_4
private theorem n7633_0_0j10 : SpanFeatureComponent (atomOwner ⟨7633,by decide⟩) 132 (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7633_valid endpointValue7634_valid endpointPass7633_10
theorem atomReplay7633 : Numerics.SpanFeatureBounds (atomOwner ⟨7633,by decide⟩) (atomSpan ⟨7633,by decide⟩) (atomLeft ⟨7633,by decide⟩) (atomRight ⟨7633,by decide⟩) := by
  have hs : atomSpan ⟨7633,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7633,by decide⟩ = (⟨3747882079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7633,by decide⟩ = (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7633_0_0j0
  · exact n7633_0_0j1
  · exact n7633_0_0j2
  · exact n7633_0_0j3
  · exact n7633_0_0j4
  · exact n7633_0_0j5
  · exact n7633_0_0j6
  · exact n7633_0_0j7
  · exact n7633_0_0j8
  · exact n7633_0_0j9
  · exact n7633_0_0j10
private theorem n7634_0_0j0 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t0
private theorem n7634_0_0j1 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t1
private theorem n7634_0_0j2 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t2
private theorem n7634_0_0j3 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t3
private theorem n7634_0_0j5 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t5
private theorem n7634_0_0j6 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7634_0_0v (fun _ => activeSpan132) n7634_0_0t6
private theorem n7634_0_0j7 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t7
private theorem n7634_0_0j8 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t8
private theorem n7634_0_0j9 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7634_0_0v (by simp) n7634_0_0t9
private theorem n7634_0_0j4 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7634_valid endpointValue7635_valid endpointPass7634_4
private theorem n7634_0_0j10 : SpanFeatureComponent (atomOwner ⟨7634,by decide⟩) 132 (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) (⟨3470361,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7634_valid endpointValue7635_valid endpointPass7634_10
theorem atomReplay7634 : Numerics.SpanFeatureBounds (atomOwner ⟨7634,by decide⟩) (atomSpan ⟨7634,by decide⟩) (atomLeft ⟨7634,by decide⟩) (atomRight ⟨7634,by decide⟩) := by
  have hs : atomSpan ⟨7634,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7634,by decide⟩ = (⟨29983487653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7634,by decide⟩ = (⟨3470361,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7634_0_0j0
  · exact n7634_0_0j1
  · exact n7634_0_0j2
  · exact n7634_0_0j3
  · exact n7634_0_0j4
  · exact n7634_0_0j5
  · exact n7634_0_0j6
  · exact n7634_0_0j7
  · exact n7634_0_0j8
  · exact n7634_0_0j9
  · exact n7634_0_0j10
private theorem n7635_0_0j0 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t0
private theorem n7635_0_0j1 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t1
private theorem n7635_0_0j2 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t2
private theorem n7635_0_0j3 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t3
private theorem n7635_0_0j5 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t5
private theorem n7635_0_0j6 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7635_0_0v (fun _ => activeSpan132) n7635_0_0t6
private theorem n7635_0_0j7 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t7
private theorem n7635_0_0j8 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t8
private theorem n7635_0_0j9 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7635_0_0v (by simp) n7635_0_0t9
private theorem n7635_0_0j4 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7635_valid endpointValue7636_valid endpointPass7635_4
private theorem n7635_0_0j10 : SpanFeatureComponent (atomOwner ⟨7635,by decide⟩) 132 (⟨3470361,5242880,by decide,by decide⟩ : ℚ) (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7635_valid endpointValue7636_valid endpointPass7635_10
theorem atomReplay7635 : Numerics.SpanFeatureBounds (atomOwner ⟨7635,by decide⟩) (atomSpan ⟨7635,by decide⟩) (atomLeft ⟨7635,by decide⟩) (atomRight ⟨7635,by decide⟩) := by
  have hs : atomSpan ⟨7635,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7635,by decide⟩ = (⟨3470361,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7635,by decide⟩ = (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7635_0_0j0
  · exact n7635_0_0j1
  · exact n7635_0_0j2
  · exact n7635_0_0j3
  · exact n7635_0_0j4
  · exact n7635_0_0j5
  · exact n7635_0_0j6
  · exact n7635_0_0j7
  · exact n7635_0_0j8
  · exact n7635_0_0j9
  · exact n7635_0_0j10
private theorem n7636_0_0j0 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t0
private theorem n7636_0_0j1 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t1
private theorem n7636_0_0j2 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t2
private theorem n7636_0_0j3 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t3
private theorem n7636_0_0j5 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t5
private theorem n7636_0_0j6 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7636_0_0v (fun _ => activeSpan132) n7636_0_0t6
private theorem n7636_0_0j7 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t7
private theorem n7636_0_0j8 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t8
private theorem n7636_0_0j9 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7636_0_0v (by simp) n7636_0_0t9
private theorem n7636_0_0j4 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7636_valid endpointValue7637_valid endpointPass7636_4
private theorem n7636_0_0j10 : SpanFeatureComponent (atomOwner ⟨7636,by decide⟩) 132 (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7636_valid endpointValue7637_valid endpointPass7636_10
theorem atomReplay7636 : Numerics.SpanFeatureBounds (atomOwner ⟨7636,by decide⟩) (atomSpan ⟨7636,by decide⟩) (atomLeft ⟨7636,by decide⟩) (atomRight ⟨7636,by decide⟩) := by
  have hs : atomSpan ⟨7636,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7636,by decide⟩ = (⟨29984350787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7636,by decide⟩ = (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7636_0_0j0
  · exact n7636_0_0j1
  · exact n7636_0_0j2
  · exact n7636_0_0j3
  · exact n7636_0_0j4
  · exact n7636_0_0j5
  · exact n7636_0_0j6
  · exact n7636_0_0j7
  · exact n7636_0_0j8
  · exact n7636_0_0j9
  · exact n7636_0_0j10
private theorem n7637_0_0j0 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t0
private theorem n7637_0_0j1 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t1
private theorem n7637_0_0j2 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t2
private theorem n7637_0_0j3 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t3
private theorem n7637_0_0j5 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t5
private theorem n7637_0_0j6 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7637_0_0v (fun _ => activeSpan132) n7637_0_0t6
private theorem n7637_0_0j7 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t7
private theorem n7637_0_0j8 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t8
private theorem n7637_0_0j9 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7637_0_0v (by simp) n7637_0_0t9
private theorem n7637_0_0j4 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7637_valid endpointValue7638_valid endpointPass7637_4
private theorem n7637_0_0j10 : SpanFeatureComponent (atomOwner ⟨7637,by decide⟩) 132 (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7637_valid endpointValue7638_valid endpointPass7637_10
theorem atomReplay7637 : Numerics.SpanFeatureBounds (atomOwner ⟨7637,by decide⟩) (atomSpan ⟨7637,by decide⟩) (atomLeft ⟨7637,by decide⟩) (atomRight ⟨7637,by decide⟩) := by
  have hs : atomSpan ⟨7637,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7637,by decide⟩ = (⟨3748097861,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7637,by decide⟩ = (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7637_0_0j0
  · exact n7637_0_0j1
  · exact n7637_0_0j2
  · exact n7637_0_0j3
  · exact n7637_0_0j4
  · exact n7637_0_0j5
  · exact n7637_0_0j6
  · exact n7637_0_0j7
  · exact n7637_0_0j8
  · exact n7637_0_0j9
  · exact n7637_0_0j10
private theorem n7638_0_0j0 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t0
private theorem n7638_0_0j1 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t1
private theorem n7638_0_0j2 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t2
private theorem n7638_0_0j3 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t3
private theorem n7638_0_0j5 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t5
private theorem n7638_0_0j6 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7638_0_0v (fun _ => activeSpan132) n7638_0_0t6
private theorem n7638_0_0j7 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t7
private theorem n7638_0_0j8 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t8
private theorem n7638_0_0j9 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7638_0_0v (by simp) n7638_0_0t9
private theorem n7638_0_0j4 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7638_valid endpointValue7639_valid endpointPass7638_4
private theorem n7638_0_0j10 : SpanFeatureComponent (atomOwner ⟨7638,by decide⟩) 132 (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) (⟨58565719,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7638_valid endpointValue7639_valid endpointPass7638_10
theorem atomReplay7638 : Numerics.SpanFeatureBounds (atomOwner ⟨7638,by decide⟩) (atomSpan ⟨7638,by decide⟩) (atomLeft ⟨7638,by decide⟩) (atomRight ⟨7638,by decide⟩) := by
  have hs : atomSpan ⟨7638,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7638,by decide⟩ = (⟨1110563531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7638,by decide⟩ = (⟨58565719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7638_0_0j0
  · exact n7638_0_0j1
  · exact n7638_0_0j2
  · exact n7638_0_0j3
  · exact n7638_0_0j4
  · exact n7638_0_0j5
  · exact n7638_0_0j6
  · exact n7638_0_0j7
  · exact n7638_0_0j8
  · exact n7638_0_0j9
  · exact n7638_0_0j10
private theorem n7639_0_0j0 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t0
private theorem n7639_0_0j1 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t1
private theorem n7639_0_0j2 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t2
private theorem n7639_0_0j3 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t3
private theorem n7639_0_0j5 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t5
private theorem n7639_0_0j6 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7639_0_0v (fun _ => activeSpan132) n7639_0_0t6
private theorem n7639_0_0j7 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t7
private theorem n7639_0_0j8 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t8
private theorem n7639_0_0j9 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7639_0_0v (by simp) n7639_0_0t9
private theorem n7639_0_0j4 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7639_valid endpointValue7640_valid endpointPass7639_4
private theorem n7639_0_0j10 : SpanFeatureComponent (atomOwner ⟨7639,by decide⟩) 132 (⟨58565719,88473600,by decide,by decide⟩ : ℚ) (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7639_valid endpointValue7640_valid endpointPass7639_10
theorem atomReplay7639 : Numerics.SpanFeatureBounds (atomOwner ⟨7639,by decide⟩) (atomSpan ⟨7639,by decide⟩) (atomLeft ⟨7639,by decide⟩) (atomRight ⟨7639,by decide⟩) := by
  have hs : atomSpan ⟨7639,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7639,by decide⟩ = (⟨58565719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7639,by decide⟩ = (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7639_0_0j0
  · exact n7639_0_0j1
  · exact n7639_0_0j2
  · exact n7639_0_0j3
  · exact n7639_0_0j4
  · exact n7639_0_0j5
  · exact n7639_0_0j6
  · exact n7639_0_0j7
  · exact n7639_0_0j8
  · exact n7639_0_0j9
  · exact n7639_0_0j10
private theorem n7640_0_0j0 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t0
private theorem n7640_0_0j1 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t1
private theorem n7640_0_0j2 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t2
private theorem n7640_0_0j3 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t3
private theorem n7640_0_0j5 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t5
private theorem n7640_0_0j6 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7640_0_0v (fun _ => activeSpan132) n7640_0_0t6
private theorem n7640_0_0j7 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t7
private theorem n7640_0_0j8 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t8
private theorem n7640_0_0j9 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7640_0_0v (by simp) n7640_0_0t9
private theorem n7640_0_0j4 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7640_valid endpointValue7641_valid endpointPass7640_4
private theorem n7640_0_0j10 : SpanFeatureComponent (atomOwner ⟨7640,by decide⟩) 132 (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) (⟨138826457,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7640_valid endpointValue7641_valid endpointPass7640_10
theorem atomReplay7640 : Numerics.SpanFeatureBounds (atomOwner ⟨7640,by decide⟩) (atomSpan ⟨7640,by decide⟩) (atomLeft ⟨7640,by decide⟩) (atomRight ⟨7640,by decide⟩) := by
  have hs : atomSpan ⟨7640,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7640,by decide⟩ = (⟨5997216251,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7640,by decide⟩ = (⟨138826457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7640_0_0j0
  · exact n7640_0_0j1
  · exact n7640_0_0j2
  · exact n7640_0_0j3
  · exact n7640_0_0j4
  · exact n7640_0_0j5
  · exact n7640_0_0j6
  · exact n7640_0_0j7
  · exact n7640_0_0j8
  · exact n7640_0_0j9
  · exact n7640_0_0j10
private theorem n7641_0_0j0 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t0
private theorem n7641_0_0j1 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t1
private theorem n7641_0_0j2 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t2
private theorem n7641_0_0j3 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t3
private theorem n7641_0_0j5 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t5
private theorem n7641_0_0j6 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7641_0_0v (fun _ => activeSpan132) n7641_0_0t6
private theorem n7641_0_0j7 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t7
private theorem n7641_0_0j8 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t8
private theorem n7641_0_0j9 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7641_0_0v (by simp) n7641_0_0t9
private theorem n7641_0_0j4 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7641_valid endpointValue7642_valid endpointPass7641_4
private theorem n7641_0_0j10 : SpanFeatureComponent (atomOwner ⟨7641,by decide⟩) 132 (⟨138826457,209715200,by decide,by decide⟩ : ℚ) (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7641_valid endpointValue7642_valid endpointPass7641_10
theorem atomReplay7641 : Numerics.SpanFeatureBounds (atomOwner ⟨7641,by decide⟩) (atomSpan ⟨7641,by decide⟩) (atomLeft ⟨7641,by decide⟩) (atomRight ⟨7641,by decide⟩) := by
  have hs : atomSpan ⟨7641,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7641,by decide⟩ = (⟨138826457,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7641,by decide⟩ = (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7641_0_0j0
  · exact n7641_0_0j1
  · exact n7641_0_0j2
  · exact n7641_0_0j3
  · exact n7641_0_0j4
  · exact n7641_0_0j5
  · exact n7641_0_0j6
  · exact n7641_0_0j7
  · exact n7641_0_0j8
  · exact n7641_0_0j9
  · exact n7641_0_0j10
private theorem n7642_0_0j0 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t0
private theorem n7642_0_0j1 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t1
private theorem n7642_0_0j2 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t2
private theorem n7642_0_0j3 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t3
private theorem n7642_0_0j5 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t5
private theorem n7642_0_0j6 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7642_0_0v (fun _ => activeSpan132) n7642_0_0t6
private theorem n7642_0_0j7 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t7
private theorem n7642_0_0j8 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t8
private theorem n7642_0_0j9 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7642_0_0v (by simp) n7642_0_0t9
private theorem n7642_0_0j4 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7642_valid endpointValue7643_valid endpointPass7642_4
private theorem n7642_0_0j10 : SpanFeatureComponent (atomOwner ⟨7642,by decide⟩) 132 (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) (⟨468552853,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7642_valid endpointValue7643_valid endpointPass7642_10
theorem atomReplay7642 : Numerics.SpanFeatureBounds (atomOwner ⟨7642,by decide⟩) (atomSpan ⟨7642,by decide⟩) (atomLeft ⟨7642,by decide⟩) (atomRight ⟨7642,by decide⟩) := by
  have hs : atomSpan ⟨7642,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7642,by decide⟩ = (⟨29986948493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7642,by decide⟩ = (⟨468552853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7642_0_0j0
  · exact n7642_0_0j1
  · exact n7642_0_0j2
  · exact n7642_0_0j3
  · exact n7642_0_0j4
  · exact n7642_0_0j5
  · exact n7642_0_0j6
  · exact n7642_0_0j7
  · exact n7642_0_0j8
  · exact n7642_0_0j9
  · exact n7642_0_0j10
private theorem n7643_0_0j0 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t0
private theorem n7643_0_0j1 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t1
private theorem n7643_0_0j2 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t2
private theorem n7643_0_0j3 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t3
private theorem n7643_0_0j5 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t5
private theorem n7643_0_0j6 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7643_0_0v (fun _ => activeSpan132) n7643_0_0t6
private theorem n7643_0_0j7 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t7
private theorem n7643_0_0j8 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t8
private theorem n7643_0_0j9 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7643_0_0v (by simp) n7643_0_0t9
private theorem n7643_0_0j4 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7643_valid endpointValue7644_valid endpointPass7643_4
private theorem n7643_0_0j10 : SpanFeatureComponent (atomOwner ⟨7643,by decide⟩) 132 (⟨468552853,707788800,by decide,by decide⟩ : ℚ) (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7643_valid endpointValue7644_valid endpointPass7643_10
theorem atomReplay7643 : Numerics.SpanFeatureBounds (atomOwner ⟨7643,by decide⟩) (atomSpan ⟨7643,by decide⟩) (atomLeft ⟨7643,by decide⟩) (atomRight ⟨7643,by decide⟩) := by
  have hs : atomSpan ⟨7643,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7643,by decide⟩ = (⟨468552853,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7643,by decide⟩ = (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7643_0_0j0
  · exact n7643_0_0j1
  · exact n7643_0_0j2
  · exact n7643_0_0j3
  · exact n7643_0_0j4
  · exact n7643_0_0j5
  · exact n7643_0_0j6
  · exact n7643_0_0j7
  · exact n7643_0_0j8
  · exact n7643_0_0j9
  · exact n7643_0_0j10
private theorem n7644_0_0j0 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t0
private theorem n7644_0_0j1 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t1
private theorem n7644_0_0j2 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t2
private theorem n7644_0_0j3 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t3
private theorem n7644_0_0j5 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t5
private theorem n7644_0_0j6 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7644_0_0v (fun _ => activeSpan132) n7644_0_0t6
private theorem n7644_0_0j7 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t7
private theorem n7644_0_0j8 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t8
private theorem n7644_0_0j9 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7644_0_0v (by simp) n7644_0_0t9
private theorem n7644_0_0j4 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7644_valid endpointValue7645_valid endpointPass7644_4
private theorem n7644_0_0j10 : SpanFeatureComponent (atomOwner ⟨7644,by decide⟩) 132 (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7644_valid endpointValue7645_valid endpointPass7644_10
theorem atomReplay7644 : Numerics.SpanFeatureBounds (atomOwner ⟨7644,by decide⟩) (atomSpan ⟨7644,by decide⟩) (atomLeft ⟨7644,by decide⟩) (atomRight ⟨7644,by decide⟩) := by
  have hs : atomSpan ⟨7644,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7644,by decide⟩ = (⟨1110659889,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7644,by decide⟩ = (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7644_0_0j0
  · exact n7644_0_0j1
  · exact n7644_0_0j2
  · exact n7644_0_0j3
  · exact n7644_0_0j4
  · exact n7644_0_0j5
  · exact n7644_0_0j6
  · exact n7644_0_0j7
  · exact n7644_0_0j8
  · exact n7644_0_0j9
  · exact n7644_0_0j10
private theorem n7645_0_0j0 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t0
private theorem n7645_0_0j1 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t1
private theorem n7645_0_0j2 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t2
private theorem n7645_0_0j3 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t3
private theorem n7645_0_0j5 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t5
private theorem n7645_0_0j6 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7645_0_0v (fun _ => activeSpan132) n7645_0_0t6
private theorem n7645_0_0j7 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t7
private theorem n7645_0_0j8 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t8
private theorem n7645_0_0j9 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7645_0_0v (by simp) n7645_0_0t9
private theorem n7645_0_0j4 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7645_valid endpointValue7646_valid endpointPass7645_4
private theorem n7645_0_0j10 : SpanFeatureComponent (atomOwner ⟨7645,by decide⟩) 132 (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7645_valid endpointValue7646_valid endpointPass7645_10
theorem atomReplay7645 : Numerics.SpanFeatureBounds (atomOwner ⟨7645,by decide⟩) (atomSpan ⟨7645,by decide⟩) (atomLeft ⟨7645,by decide⟩) (atomRight ⟨7645,by decide⟩) := by
  have hs : atomSpan ⟨7645,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7645,by decide⟩ = (⟨749706293,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7645,by decide⟩ = (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7645_0_0j0
  · exact n7645_0_0j1
  · exact n7645_0_0j2
  · exact n7645_0_0j3
  · exact n7645_0_0j4
  · exact n7645_0_0j5
  · exact n7645_0_0j6
  · exact n7645_0_0j7
  · exact n7645_0_0j8
  · exact n7645_0_0j9
  · exact n7645_0_0j10
private theorem n7646_0_0j0 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t0
private theorem n7646_0_0j1 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t1
private theorem n7646_0_0j2 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t2
private theorem n7646_0_0j3 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t3
private theorem n7646_0_0j5 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t5
private theorem n7646_0_0j6 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7646_0_0v (fun _ => activeSpan132) n7646_0_0t6
private theorem n7646_0_0j7 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t7
private theorem n7646_0_0j8 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t8
private theorem n7646_0_0j9 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7646_0_0v (by simp) n7646_0_0t9
private theorem n7646_0_0j4 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7646_valid endpointValue7647_valid endpointPass7646_4
private theorem n7646_0_0j10 : SpanFeatureComponent (atomOwner ⟨7646,by decide⟩) 132 (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) (⟨271169,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7646_valid endpointValue7647_valid endpointPass7646_10
theorem atomReplay7646 : Numerics.SpanFeatureBounds (atomOwner ⟨7646,by decide⟩) (atomSpan ⟨7646,by decide⟩) (atomLeft ⟨7646,by decide⟩) (atomRight ⟨7646,by decide⟩) := by
  have hs : atomSpan ⟨7646,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7646,by decide⟩ = (⟨29988686737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7646,by decide⟩ = (⟨271169,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7646_0_0j0
  · exact n7646_0_0j1
  · exact n7646_0_0j2
  · exact n7646_0_0j3
  · exact n7646_0_0j4
  · exact n7646_0_0j5
  · exact n7646_0_0j6
  · exact n7646_0_0j7
  · exact n7646_0_0j8
  · exact n7646_0_0j9
  · exact n7646_0_0j10
private theorem n7647_0_0j0 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t0
private theorem n7647_0_0j1 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t1
private theorem n7647_0_0j2 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t2
private theorem n7647_0_0j3 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t3
private theorem n7647_0_0j5 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t5
private theorem n7647_0_0j6 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7647_0_0v (fun _ => activeSpan132) n7647_0_0t6
private theorem n7647_0_0j7 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t7
private theorem n7647_0_0j8 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t8
private theorem n7647_0_0j9 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7647_0_0v (by simp) n7647_0_0t9
private theorem n7647_0_0j4 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7647_valid endpointValue7648_valid endpointPass7647_4
private theorem n7647_0_0j10 : SpanFeatureComponent (atomOwner ⟨7647,by decide⟩) 132 (⟨271169,409600,by decide,by decide⟩ : ℚ) (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7647_valid endpointValue7648_valid endpointPass7647_10
theorem atomReplay7647 : Numerics.SpanFeatureBounds (atomOwner ⟨7647,by decide⟩) (atomSpan ⟨7647,by decide⟩) (atomLeft ⟨7647,by decide⟩) (atomRight ⟨7647,by decide⟩) := by
  have hs : atomSpan ⟨7647,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7647,by decide⟩ = (⟨271169,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7647,by decide⟩ = (⟨29989557647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7647_0_0j0
  · exact n7647_0_0j1
  · exact n7647_0_0j2
  · exact n7647_0_0j3
  · exact n7647_0_0j4
  · exact n7647_0_0j5
  · exact n7647_0_0j6
  · exact n7647_0_0j7
  · exact n7647_0_0j8
  · exact n7647_0_0j9
  · exact n7647_0_0j10

theorem replayPart238 : CoversIndices AtomReplayed 7616 7648 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7616 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7616
  · intro h
    exact atomReplay7617
  · intro h
    exact atomReplay7618
  · intro h
    exact atomReplay7619
  · intro h
    exact atomReplay7620
  · intro h
    exact atomReplay7621
  · intro h
    exact atomReplay7622
  · intro h
    exact atomReplay7623
  · intro h
    exact atomReplay7624
  · intro h
    exact atomReplay7625
  · intro h
    exact atomReplay7626
  · intro h
    exact atomReplay7627
  · intro h
    exact atomReplay7628
  · intro h
    exact atomReplay7629
  · intro h
    exact atomReplay7630
  · intro h
    exact atomReplay7631
  · intro h
    exact atomReplay7632
  · intro h
    exact atomReplay7633
  · intro h
    exact atomReplay7634
  · intro h
    exact atomReplay7635
  · intro h
    exact atomReplay7636
  · intro h
    exact atomReplay7637
  · intro h
    exact atomReplay7638
  · intro h
    exact atomReplay7639
  · intro h
    exact atomReplay7640
  · intro h
    exact atomReplay7641
  · intro h
    exact atomReplay7642
  · intro h
    exact atomReplay7643
  · intro h
    exact atomReplay7644
  · intro h
    exact atomReplay7645
  · intro h
    exact atomReplay7646
  · intro h
    exact atomReplay7647
end Frankl.CertificateFeature
