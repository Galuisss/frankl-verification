import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part331
import Frankl.CertificateFeatureReplay.Part329
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10592_0_0j0 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t0
private theorem n10592_0_0j1 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t1
private theorem n10592_0_0j2 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t2
private theorem n10592_0_0j3 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t3
private theorem n10592_0_0j5 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t5
private theorem n10592_0_0j6 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10592_0_0v (fun _ => activeSpan137) n10592_0_0t6
private theorem n10592_0_0j7 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t7
private theorem n10592_0_0j8 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t8
private theorem n10592_0_0j9 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10592_0_0v (by simp) n10592_0_0t9
private theorem n10592_0_0j4 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10592_valid endpointValue10593_valid endpointPass10592_4
private theorem n10592_0_0j10 : SpanFeatureComponent (atomOwner ⟨10592,by decide⟩) 137 (⟨486247573,707788800,by decide,by decide⟩ : ℚ) (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10592_valid endpointValue10593_valid endpointPass10592_10
theorem atomReplay10592 : Numerics.SpanFeatureBounds (atomOwner ⟨10592,by decide⟩) (atomSpan ⟨10592,by decide⟩) (atomLeft ⟨10592,by decide⟩) (atomRight ⟨10592,by decide⟩) := by
  have hs : atomSpan ⟨10592,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10592,by decide⟩ = (⟨486247573,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10592,by decide⟩ = (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10592_0_0j0
  · exact n10592_0_0j1
  · exact n10592_0_0j2
  · exact n10592_0_0j3
  · exact n10592_0_0j4
  · exact n10592_0_0j5
  · exact n10592_0_0j6
  · exact n10592_0_0j7
  · exact n10592_0_0j8
  · exact n10592_0_0j9
  · exact n10592_0_0j10
private theorem n10593_0_0j0 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t0
private theorem n10593_0_0j1 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t1
private theorem n10593_0_0j2 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t2
private theorem n10593_0_0j3 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t3
private theorem n10593_0_0j5 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t5
private theorem n10593_0_0j6 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10593_0_0v (fun _ => activeSpan137) n10593_0_0t6
private theorem n10593_0_0j7 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t7
private theorem n10593_0_0j8 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t8
private theorem n10593_0_0j9 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10593_0_0v (by simp) n10593_0_0t9
private theorem n10593_0_0j4 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10593_valid endpointValue10594_valid endpointPass10593_4
private theorem n10593_0_0j10 : SpanFeatureComponent (atomOwner ⟨10593,by decide⟩) 137 (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) (⟨155603569,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10593_valid endpointValue10594_valid endpointPass10593_10
theorem atomReplay10593 : Numerics.SpanFeatureBounds (atomOwner ⟨10593,by decide⟩) (atomSpan ⟨10593,by decide⟩) (atomLeft ⟨10593,by decide⟩) (atomRight ⟨10593,by decide⟩) := by
  have hs : atomSpan ⟨10593,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10593,by decide⟩ = (⟨1152602929,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10593,by decide⟩ = (⟨155603569,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10593_0_0j0
  · exact n10593_0_0j1
  · exact n10593_0_0j2
  · exact n10593_0_0j3
  · exact n10593_0_0j4
  · exact n10593_0_0j5
  · exact n10593_0_0j6
  · exact n10593_0_0j7
  · exact n10593_0_0j8
  · exact n10593_0_0j9
  · exact n10593_0_0j10
private theorem n10594_0_0j0 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t0
private theorem n10594_0_0j1 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t1
private theorem n10594_0_0j2 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t2
private theorem n10594_0_0j3 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t3
private theorem n10594_0_0j5 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t5
private theorem n10594_0_0j6 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10594_0_0v (fun _ => activeSpan137) n10594_0_0t6
private theorem n10594_0_0j7 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t7
private theorem n10594_0_0j8 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t8
private theorem n10594_0_0j9 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10594_0_0v (by simp) n10594_0_0t9
private theorem n10594_0_0j4 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10594_valid endpointValue10595_valid endpointPass10594_4
private theorem n10594_0_0j10 : SpanFeatureComponent (atomOwner ⟨10594,by decide⟩) 137 (⟨155603569,226492416,by decide,by decide⟩ : ℚ) (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10594_valid endpointValue10595_valid endpointPass10594_10
theorem atomReplay10594 : Numerics.SpanFeatureBounds (atomOwner ⟨10594,by decide⟩) (atomSpan ⟨10594,by decide⟩) (atomLeft ⟨10594,by decide⟩) (atomRight ⟨10594,by decide⟩) := by
  have hs : atomSpan ⟨10594,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10594,by decide⟩ = (⟨155603569,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10594,by decide⟩ = (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10594_0_0j0
  · exact n10594_0_0j1
  · exact n10594_0_0j2
  · exact n10594_0_0j3
  · exact n10594_0_0j4
  · exact n10594_0_0j5
  · exact n10594_0_0j6
  · exact n10594_0_0j7
  · exact n10594_0_0j8
  · exact n10594_0_0j9
  · exact n10594_0_0j10
private theorem n10595_0_0j0 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t0
private theorem n10595_0_0j1 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t1
private theorem n10595_0_0j2 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t2
private theorem n10595_0_0j3 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t3
private theorem n10595_0_0j5 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t5
private theorem n10595_0_0j6 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10595_0_0v (fun _ => activeSpan137) n10595_0_0t6
private theorem n10595_0_0j7 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t7
private theorem n10595_0_0j8 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t8
private theorem n10595_0_0j9 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10595_0_0v (by simp) n10595_0_0t9
private theorem n10595_0_0j4 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10595_valid endpointValue10596_valid endpointPass10595_4
private theorem n10595_0_0j10 : SpanFeatureComponent (atomOwner ⟨10595,by decide⟩) 137 (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) (⟨281409,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10595_valid endpointValue10596_valid endpointPass10595_10
theorem atomReplay10595 : Numerics.SpanFeatureBounds (atomOwner ⟨10595,by decide⟩) (atomSpan ⟨10595,by decide⟩) (atomLeft ⟨10595,by decide⟩) (atomRight ⟨10595,by decide⟩) := by
  have hs : atomSpan ⟨10595,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10595,by decide⟩ = (⟨31121148817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10595,by decide⟩ = (⟨281409,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10595_0_0j0
  · exact n10595_0_0j1
  · exact n10595_0_0j2
  · exact n10595_0_0j3
  · exact n10595_0_0j4
  · exact n10595_0_0j5
  · exact n10595_0_0j6
  · exact n10595_0_0j7
  · exact n10595_0_0j8
  · exact n10595_0_0j9
  · exact n10595_0_0j10
private theorem n10596_0_0j0 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t0
private theorem n10596_0_0j1 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t1
private theorem n10596_0_0j2 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t2
private theorem n10596_0_0j3 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t3
private theorem n10596_0_0j5 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t5
private theorem n10596_0_0j6 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10596_0_0v (fun _ => activeSpan137) n10596_0_0t6
private theorem n10596_0_0j7 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t7
private theorem n10596_0_0j8 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t8
private theorem n10596_0_0j9 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10596_0_0v (by simp) n10596_0_0t9
private theorem n10596_0_0j4 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10596_valid endpointValue10597_valid endpointPass10596_4
private theorem n10596_0_0j10 : SpanFeatureComponent (atomOwner ⟨10596,by decide⟩) 137 (⟨281409,409600,by decide,by decide⟩ : ℚ) (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10596_valid endpointValue10597_valid endpointPass10596_10
theorem atomReplay10596 : Numerics.SpanFeatureBounds (atomOwner ⟨10596,by decide⟩) (atomSpan ⟨10596,by decide⟩) (atomLeft ⟨10596,by decide⟩) (atomRight ⟨10596,by decide⟩) := by
  have hs : atomSpan ⟨10596,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10596,by decide⟩ = (⟨281409,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10596,by decide⟩ = (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10596_0_0j0
  · exact n10596_0_0j1
  · exact n10596_0_0j2
  · exact n10596_0_0j3
  · exact n10596_0_0j4
  · exact n10596_0_0j5
  · exact n10596_0_0j6
  · exact n10596_0_0j7
  · exact n10596_0_0j8
  · exact n10596_0_0j9
  · exact n10596_0_0j10
private theorem n10597_0_0j0 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t0
private theorem n10597_0_0j1 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t1
private theorem n10597_0_0j2 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t2
private theorem n10597_0_0j3 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t3
private theorem n10597_0_0j5 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t5
private theorem n10597_0_0j6 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10597_0_0v (fun _ => activeSpan137) n10597_0_0t6
private theorem n10597_0_0j7 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t7
private theorem n10597_0_0j8 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t8
private theorem n10597_0_0j9 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10597_0_0v (by simp) n10597_0_0t9
private theorem n10597_0_0j4 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10597_valid endpointValue10598_valid endpointPass10597_4
private theorem n10597_0_0j10 : SpanFeatureComponent (atomOwner ⟨10597,by decide⟩) 137 (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10597_valid endpointValue10598_valid endpointPass10597_10
theorem atomReplay10597 : Numerics.SpanFeatureBounds (atomOwner ⟨10597,by decide⟩) (atomSpan ⟨10597,by decide⟩) (atomLeft ⟨10597,by decide⟩) (atomRight ⟨10597,by decide⟩) := by
  have hs : atomSpan ⟨10597,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10597,by decide⟩ = (⟨31122019727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10597,by decide⟩ = (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10597_0_0j0
  · exact n10597_0_0j1
  · exact n10597_0_0j2
  · exact n10597_0_0j3
  · exact n10597_0_0j4
  · exact n10597_0_0j5
  · exact n10597_0_0j6
  · exact n10597_0_0j7
  · exact n10597_0_0j8
  · exact n10597_0_0j9
  · exact n10597_0_0j10
private theorem n10598_0_0j0 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t0
private theorem n10598_0_0j1 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t1
private theorem n10598_0_0j2 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t2
private theorem n10598_0_0j3 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t3
private theorem n10598_0_0j5 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t5
private theorem n10598_0_0j6 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10598_0_0v (fun _ => activeSpan137) n10598_0_0t6
private theorem n10598_0_0j7 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t7
private theorem n10598_0_0j8 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t8
private theorem n10598_0_0j9 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10598_0_0v (by simp) n10598_0_0t9
private theorem n10598_0_0j4 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10598_valid endpointValue10599_valid endpointPass10598_4
private theorem n10598_0_0j10 : SpanFeatureComponent (atomOwner ⟨10598,by decide⟩) 137 (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) (⟨230539939,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10598_valid endpointValue10599_valid endpointPass10598_10
theorem atomReplay10598 : Numerics.SpanFeatureBounds (atomOwner ⟨10598,by decide⟩) (atomSpan ⟨10598,by decide⟩) (atomLeft ⟨10598,by decide⟩) (atomRight ⟨10598,by decide⟩) := by
  have hs : atomSpan ⟨10598,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10598,by decide⟩ = (⟨3890306951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10598,by decide⟩ = (⟨230539939,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10598_0_0j0
  · exact n10598_0_0j1
  · exact n10598_0_0j2
  · exact n10598_0_0j3
  · exact n10598_0_0j4
  · exact n10598_0_0j5
  · exact n10598_0_0j6
  · exact n10598_0_0j7
  · exact n10598_0_0j8
  · exact n10598_0_0j9
  · exact n10598_0_0j10
private theorem n10599_0_0j0 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t0
private theorem n10599_0_0j1 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t1
private theorem n10599_0_0j2 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t2
private theorem n10599_0_0j3 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t3
private theorem n10599_0_0j5 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t5
private theorem n10599_0_0j6 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10599_0_0v (fun _ => activeSpan137) n10599_0_0t6
private theorem n10599_0_0j7 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t7
private theorem n10599_0_0j8 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t8
private theorem n10599_0_0j9 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10599_0_0v (by simp) n10599_0_0t9
private theorem n10599_0_0j4 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10599_valid endpointValue10600_valid endpointPass10599_4
private theorem n10599_0_0j10 : SpanFeatureComponent (atomOwner ⟨10599,by decide⟩) 137 (⟨230539939,335544320,by decide,by decide⟩ : ℚ) (⟨486302003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10599_valid endpointValue10600_valid endpointPass10599_10
theorem atomReplay10599 : Numerics.SpanFeatureBounds (atomOwner ⟨10599,by decide⟩) (atomSpan ⟨10599,by decide⟩) (atomLeft ⟨10599,by decide⟩) (atomRight ⟨10599,by decide⟩) := by
  have hs : atomSpan ⟨10599,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10599,by decide⟩ = (⟨230539939,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10599,by decide⟩ = (⟨486302003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10599_0_0j0
  · exact n10599_0_0j1
  · exact n10599_0_0j2
  · exact n10599_0_0j3
  · exact n10599_0_0j4
  · exact n10599_0_0j5
  · exact n10599_0_0j6
  · exact n10599_0_0j7
  · exact n10599_0_0j8
  · exact n10599_0_0j9
  · exact n10599_0_0j10
private theorem n10600_0_0j0 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t0
private theorem n10600_0_0j1 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t1
private theorem n10600_0_0j2 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t2
private theorem n10600_0_0j3 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t3
private theorem n10600_0_0j5 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t5
private theorem n10600_0_0j6 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10600_0_0v (fun _ => activeSpan137) n10600_0_0t6
private theorem n10600_0_0j7 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t7
private theorem n10600_0_0j8 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t8
private theorem n10600_0_0j9 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10600_0_0v (by simp) n10600_0_0t9
private theorem n10600_0_0j4 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10600_valid endpointValue10601_valid endpointPass10600_4
private theorem n10600_0_0j10 : SpanFeatureComponent (atomOwner ⟨10600,by decide⟩) 137 (⟨486302003,707788800,by decide,by decide⟩ : ℚ) (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10600_valid endpointValue10601_valid endpointPass10600_10
theorem atomReplay10600 : Numerics.SpanFeatureBounds (atomOwner ⟨10600,by decide⟩) (atomSpan ⟨10600,by decide⟩) (atomLeft ⟨10600,by decide⟩) (atomRight ⟨10600,by decide⟩) := by
  have hs : atomSpan ⟨10600,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10600,by decide⟩ = (⟨486302003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10600,by decide⟩ = (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10600_0_0j0
  · exact n10600_0_0j1
  · exact n10600_0_0j2
  · exact n10600_0_0j3
  · exact n10600_0_0j4
  · exact n10600_0_0j5
  · exact n10600_0_0j6
  · exact n10600_0_0j7
  · exact n10600_0_0j8
  · exact n10600_0_0j9
  · exact n10600_0_0j10
private theorem n10601_0_0j0 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t0
private theorem n10601_0_0j1 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t1
private theorem n10601_0_0j2 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t2
private theorem n10601_0_0j3 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t3
private theorem n10601_0_0j5 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t5
private theorem n10601_0_0j6 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10601_0_0v (fun _ => activeSpan137) n10601_0_0t6
private theorem n10601_0_0j7 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t7
private theorem n10601_0_0j8 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t8
private theorem n10601_0_0j9 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10601_0_0v (by simp) n10601_0_0t9
private theorem n10601_0_0j4 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10601_valid endpointValue10602_valid endpointPass10601_4
private theorem n10601_0_0j10 : SpanFeatureComponent (atomOwner ⟨10601,by decide⟩) 137 (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) (⟨144093527,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10601_valid endpointValue10602_valid endpointPass10601_10
theorem atomReplay10601 : Numerics.SpanFeatureBounds (atomOwner ⟨10601,by decide⟩) (atomSpan ⟨10601,by decide⟩) (atomLeft ⟨10601,by decide⟩) (atomRight ⟨10601,by decide⟩) := by
  have hs : atomSpan ⟨10601,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10601,by decide⟩ = (⟨31123764883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10601,by decide⟩ = (⟨144093527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10601_0_0j0
  · exact n10601_0_0j1
  · exact n10601_0_0j2
  · exact n10601_0_0j3
  · exact n10601_0_0j4
  · exact n10601_0_0j5
  · exact n10601_0_0j6
  · exact n10601_0_0j7
  · exact n10601_0_0j8
  · exact n10601_0_0j9
  · exact n10601_0_0j10
private theorem n10602_0_0j0 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t0
private theorem n10602_0_0j1 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t1
private theorem n10602_0_0j2 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t2
private theorem n10602_0_0j3 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t3
private theorem n10602_0_0j5 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t5
private theorem n10602_0_0j6 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10602_0_0v (fun _ => activeSpan137) n10602_0_0t6
private theorem n10602_0_0j7 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t7
private theorem n10602_0_0j8 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t8
private theorem n10602_0_0j9 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10602_0_0v (by simp) n10602_0_0t9
private theorem n10602_0_0j4 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10602_valid endpointValue10603_valid endpointPass10602_4
private theorem n10602_0_0j10 : SpanFeatureComponent (atomOwner ⟨10602,by decide⟩) 137 (⟨144093527,209715200,by decide,by decide⟩ : ℚ) (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10602_valid endpointValue10603_valid endpointPass10602_10
theorem atomReplay10602 : Numerics.SpanFeatureBounds (atomOwner ⟨10602,by decide⟩) (atomSpan ⟨10602,by decide⟩) (atomLeft ⟨10602,by decide⟩) (atomRight ⟨10602,by decide⟩) := by
  have hs : atomSpan ⟨10602,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10602,by decide⟩ = (⟨144093527,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10602,by decide⟩ = (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10602_0_0j0
  · exact n10602_0_0j1
  · exact n10602_0_0j2
  · exact n10602_0_0j3
  · exact n10602_0_0j4
  · exact n10602_0_0j5
  · exact n10602_0_0j6
  · exact n10602_0_0j7
  · exact n10602_0_0j8
  · exact n10602_0_0j9
  · exact n10602_0_0j10
private theorem n10603_0_0j0 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t0
private theorem n10603_0_0j1 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t1
private theorem n10603_0_0j2 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t2
private theorem n10603_0_0j3 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t3
private theorem n10603_0_0j5 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t5
private theorem n10603_0_0j6 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10603_0_0v (fun _ => activeSpan137) n10603_0_0t6
private theorem n10603_0_0j7 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t7
private theorem n10603_0_0j8 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t8
private theorem n10603_0_0j9 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10603_0_0v (by simp) n10603_0_0t9
private theorem n10603_0_0j4 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10603_valid endpointValue10604_valid endpointPass10603_4
private theorem n10603_0_0j10 : SpanFeatureComponent (atomOwner ⟨10603,by decide⟩) 137 (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) (⟨12158233,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10603_valid endpointValue10604_valid endpointPass10603_10
theorem atomReplay10603 : Numerics.SpanFeatureBounds (atomOwner ⟨10603,by decide⟩) (atomSpan ⟨10603,by decide⟩) (atomLeft ⟨10603,by decide⟩) (atomRight ⟨10603,by decide⟩) := by
  have hs : atomSpan ⟨10603,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10603,by decide⟩ = (⟨31124639033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10603,by decide⟩ = (⟨12158233,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10603_0_0j0
  · exact n10603_0_0j1
  · exact n10603_0_0j2
  · exact n10603_0_0j3
  · exact n10603_0_0j4
  · exact n10603_0_0j5
  · exact n10603_0_0j6
  · exact n10603_0_0j7
  · exact n10603_0_0j8
  · exact n10603_0_0j9
  · exact n10603_0_0j10
private theorem n10604_0_0j0 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t0
private theorem n10604_0_0j1 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t1
private theorem n10604_0_0j2 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t2
private theorem n10604_0_0j3 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t3
private theorem n10604_0_0j5 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t5
private theorem n10604_0_0j6 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10604_0_0v (fun _ => activeSpan137) n10604_0_0t6
private theorem n10604_0_0j7 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t7
private theorem n10604_0_0j8 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t8
private theorem n10604_0_0j9 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10604_0_0v (by simp) n10604_0_0t9
private theorem n10604_0_0j4 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10604_valid endpointValue10605_valid endpointPass10604_4
private theorem n10604_0_0j10 : SpanFeatureComponent (atomOwner ⟨10604,by decide⟩) 137 (⟨12158233,17694720,by decide,by decide⟩ : ℚ) (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10604_valid endpointValue10605_valid endpointPass10604_10
theorem atomReplay10604 : Numerics.SpanFeatureBounds (atomOwner ⟨10604,by decide⟩) (atomSpan ⟨10604,by decide⟩) (atomLeft ⟨10604,by decide⟩) (atomRight ⟨10604,by decide⟩) := by
  have hs : atomSpan ⟨10604,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10604,by decide⟩ = (⟨12158233,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10604,by decide⟩ = (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10604_0_0j0
  · exact n10604_0_0j1
  · exact n10604_0_0j2
  · exact n10604_0_0j3
  · exact n10604_0_0j4
  · exact n10604_0_0j5
  · exact n10604_0_0j6
  · exact n10604_0_0j7
  · exact n10604_0_0j8
  · exact n10604_0_0j9
  · exact n10604_0_0j10
private theorem n10605_0_0j0 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t0
private theorem n10605_0_0j1 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t1
private theorem n10605_0_0j2 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t2
private theorem n10605_0_0j3 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t3
private theorem n10605_0_0j5 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t5
private theorem n10605_0_0j6 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10605_0_0v (fun _ => activeSpan137) n10605_0_0t6
private theorem n10605_0_0j7 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t7
private theorem n10605_0_0j8 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t8
private theorem n10605_0_0j9 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10605_0_0v (by simp) n10605_0_0t9
private theorem n10605_0_0j4 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10605_valid endpointValue10606_valid endpointPass10605_4
private theorem n10605_0_0j10 : SpanFeatureComponent (atomOwner ⟨10605,by decide⟩) 137 (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10605_valid endpointValue10606_valid endpointPass10605_10
theorem atomReplay10605 : Numerics.SpanFeatureBounds (atomOwner ⟨10605,by decide⟩) (atomSpan ⟨10605,by decide⟩) (atomLeft ⟨10605,by decide⟩) (atomRight ⟨10605,by decide⟩) := by
  have hs : atomSpan ⟨10605,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10605,by decide⟩ = (⟨1152796821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10605,by decide⟩ = (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10605_0_0j0
  · exact n10605_0_0j1
  · exact n10605_0_0j2
  · exact n10605_0_0j3
  · exact n10605_0_0j4
  · exact n10605_0_0j5
  · exact n10605_0_0j6
  · exact n10605_0_0j7
  · exact n10605_0_0j8
  · exact n10605_0_0j9
  · exact n10605_0_0j10
private theorem n10606_0_0j0 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t0
private theorem n10606_0_0j1 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t1
private theorem n10606_0_0j2 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t2
private theorem n10606_0_0j3 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t3
private theorem n10606_0_0j5 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t5
private theorem n10606_0_0j6 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10606_0_0v (fun _ => activeSpan137) n10606_0_0t6
private theorem n10606_0_0j7 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t7
private theorem n10606_0_0j8 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t8
private theorem n10606_0_0j9 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10606_0_0v (by simp) n10606_0_0t9
private theorem n10606_0_0j4 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10606_valid endpointValue10607_valid endpointPass10606_4
private theorem n10606_0_0j10 : SpanFeatureComponent (atomOwner ⟨10606,by decide⟩) 137 (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10606_valid endpointValue10607_valid endpointPass10606_10
theorem atomReplay10606 : Numerics.SpanFeatureBounds (atomOwner ⟨10606,by decide⟩) (atomSpan ⟨10606,by decide⟩) (atomLeft ⟨10606,by decide⟩) (atomRight ⟨10606,by decide⟩) := by
  have hs : atomSpan ⟨10606,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10606,by decide⟩ = (⟨3890744011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10606,by decide⟩ = (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10606_0_0j0
  · exact n10606_0_0j1
  · exact n10606_0_0j2
  · exact n10606_0_0j3
  · exact n10606_0_0j4
  · exact n10606_0_0j5
  · exact n10606_0_0j6
  · exact n10606_0_0j7
  · exact n10606_0_0j8
  · exact n10606_0_0j9
  · exact n10606_0_0j10
private theorem n10607_0_0j0 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t0
private theorem n10607_0_0j1 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t1
private theorem n10607_0_0j2 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t2
private theorem n10607_0_0j3 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t3
private theorem n10607_0_0j5 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t5
private theorem n10607_0_0j6 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10607_0_0v (fun _ => activeSpan137) n10607_0_0t6
private theorem n10607_0_0j7 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t7
private theorem n10607_0_0j8 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t8
private theorem n10607_0_0j9 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10607_0_0v (by simp) n10607_0_0t9
private theorem n10607_0_0j4 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10607_valid endpointValue10608_valid endpointPass10607_4
private theorem n10607_0_0j10 : SpanFeatureComponent (atomOwner ⟨10607,by decide⟩) 137 (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) (⟨18013211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10607_valid endpointValue10608_valid endpointPass10607_10
theorem atomReplay10607 : Numerics.SpanFeatureBounds (atomOwner ⟨10607,by decide⟩) (atomSpan ⟨10607,by decide⟩) (atomLeft ⟨10607,by decide⟩) (atomRight ⟨10607,by decide⟩) := by
  have hs : atomSpan ⟨10607,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10607,by decide⟩ = (⟨31126390237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10607,by decide⟩ = (⟨18013211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10607_0_0j0
  · exact n10607_0_0j1
  · exact n10607_0_0j2
  · exact n10607_0_0j3
  · exact n10607_0_0j4
  · exact n10607_0_0j5
  · exact n10607_0_0j6
  · exact n10607_0_0j7
  · exact n10607_0_0j8
  · exact n10607_0_0j9
  · exact n10607_0_0j10
private theorem n10608_0_0j0 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t0
private theorem n10608_0_0j1 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t1
private theorem n10608_0_0j2 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t2
private theorem n10608_0_0j3 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t3
private theorem n10608_0_0j5 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t5
private theorem n10608_0_0j6 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10608_0_0v (fun _ => activeSpan137) n10608_0_0t6
private theorem n10608_0_0j7 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t7
private theorem n10608_0_0j8 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t8
private theorem n10608_0_0j9 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10608_0_0v (by simp) n10608_0_0t9
private theorem n10608_0_0j4 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10608_valid endpointValue10609_valid endpointPass10608_4
private theorem n10608_0_0j10 : SpanFeatureComponent (atomOwner ⟨10608,by decide⟩) 137 (⟨18013211,26214400,by decide,by decide⟩ : ℚ) (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10608_valid endpointValue10609_valid endpointPass10608_10
theorem atomReplay10608 : Numerics.SpanFeatureBounds (atomOwner ⟨10608,by decide⟩) (atomSpan ⟨10608,by decide⟩) (atomLeft ⟨10608,by decide⟩) (atomRight ⟨10608,by decide⟩) := by
  have hs : atomSpan ⟨10608,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10608,by decide⟩ = (⟨18013211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10608,by decide⟩ = (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10608_0_0j0
  · exact n10608_0_0j1
  · exact n10608_0_0j2
  · exact n10608_0_0j3
  · exact n10608_0_0j4
  · exact n10608_0_0j5
  · exact n10608_0_0j6
  · exact n10608_0_0j7
  · exact n10608_0_0j8
  · exact n10608_0_0j9
  · exact n10608_0_0j10
private theorem n10609_0_0j0 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t0
private theorem n10609_0_0j1 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t1
private theorem n10609_0_0j2 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t2
private theorem n10609_0_0j3 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t3
private theorem n10609_0_0j5 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t5
private theorem n10609_0_0j6 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10609_0_0v (fun _ => activeSpan137) n10609_0_0t6
private theorem n10609_0_0j7 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t7
private theorem n10609_0_0j8 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t8
private theorem n10609_0_0j9 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10609_0_0v (by simp) n10609_0_0t9
private theorem n10609_0_0j4 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10609_valid endpointValue10610_valid endpointPass10609_4
private theorem n10609_0_0j10 : SpanFeatureComponent (atomOwner ⟨10609,by decide⟩) 137 (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10609_valid endpointValue10610_valid endpointPass10609_10
theorem atomReplay10609 : Numerics.SpanFeatureBounds (atomOwner ⟨10609,by decide⟩) (atomSpan ⟨10609,by decide⟩) (atomLeft ⟨10609,by decide⟩) (atomRight ⟨10609,by decide⟩) := by
  have hs : atomSpan ⟨10609,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10609,by decide⟩ = (⟨6225453439,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10609,by decide⟩ = (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10609_0_0j0
  · exact n10609_0_0j1
  · exact n10609_0_0j2
  · exact n10609_0_0j3
  · exact n10609_0_0j4
  · exact n10609_0_0j5
  · exact n10609_0_0j6
  · exact n10609_0_0j7
  · exact n10609_0_0j8
  · exact n10609_0_0j9
  · exact n10609_0_0j10
private theorem n10610_0_0j0 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t0
private theorem n10610_0_0j1 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t1
private theorem n10610_0_0j2 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t2
private theorem n10610_0_0j3 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t3
private theorem n10610_0_0j5 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t5
private theorem n10610_0_0j6 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10610_0_0v (fun _ => activeSpan137) n10610_0_0t6
private theorem n10610_0_0j7 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t7
private theorem n10610_0_0j8 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t8
private theorem n10610_0_0j9 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10610_0_0v (by simp) n10610_0_0t9
private theorem n10610_0_0j4 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10610_valid endpointValue10611_valid endpointPass10610_4
private theorem n10610_0_0j10 : SpanFeatureComponent (atomOwner ⟨10610,by decide⟩) 137 (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10610_valid endpointValue10611_valid endpointPass10610_10
theorem atomReplay10610 : Numerics.SpanFeatureBounds (atomOwner ⟨10610,by decide⟩) (atomSpan ⟨10610,by decide⟩) (atomLeft ⟨10610,by decide⟩) (atomRight ⟨10610,by decide⟩) := by
  have hs : atomSpan ⟨10610,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10610,by decide⟩ = (⟨3890963249,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10610,by decide⟩ = (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10610_0_0j0
  · exact n10610_0_0j1
  · exact n10610_0_0j2
  · exact n10610_0_0j3
  · exact n10610_0_0j4
  · exact n10610_0_0j5
  · exact n10610_0_0j6
  · exact n10610_0_0j7
  · exact n10610_0_0j8
  · exact n10610_0_0j9
  · exact n10610_0_0j10
private theorem n10611_0_0j0 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t0
private theorem n10611_0_0j1 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t1
private theorem n10611_0_0j2 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t2
private theorem n10611_0_0j3 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t3
private theorem n10611_0_0j5 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t5
private theorem n10611_0_0j6 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10611_0_0v (fun _ => activeSpan137) n10611_0_0t6
private theorem n10611_0_0j7 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t7
private theorem n10611_0_0j8 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t8
private theorem n10611_0_0j9 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10611_0_0v (by simp) n10611_0_0t9
private theorem n10611_0_0j4 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10611_valid endpointValue10612_valid endpointPass10611_4
private theorem n10611_0_0j10 : SpanFeatureComponent (atomOwner ⟨10611,by decide⟩) 137 (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) (⟨949969,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10611_valid endpointValue10612_valid endpointPass10611_10
theorem atomReplay10611 : Numerics.SpanFeatureBounds (atomOwner ⟨10611,by decide⟩) (atomSpan ⟨10611,by decide⟩) (atomLeft ⟨10611,by decide⟩) (atomRight ⟨10611,by decide⟩) := by
  have hs : atomSpan ⟨10611,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10611,by decide⟩ = (⟨1152894259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10611,by decide⟩ = (⟨949969,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10611_0_0j0
  · exact n10611_0_0j1
  · exact n10611_0_0j2
  · exact n10611_0_0j3
  · exact n10611_0_0j4
  · exact n10611_0_0j5
  · exact n10611_0_0j6
  · exact n10611_0_0j7
  · exact n10611_0_0j8
  · exact n10611_0_0j9
  · exact n10611_0_0j10
private theorem n10612_0_0j0 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t0
private theorem n10612_0_0j1 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t1
private theorem n10612_0_0j2 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t2
private theorem n10612_0_0j3 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t3
private theorem n10612_0_0j5 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t5
private theorem n10612_0_0j6 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10612_0_0v (fun _ => activeSpan137) n10612_0_0t6
private theorem n10612_0_0j7 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t7
private theorem n10612_0_0j8 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t8
private theorem n10612_0_0j9 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10612_0_0v (by simp) n10612_0_0t9
private theorem n10612_0_0j4 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10612_valid endpointValue10613_valid endpointPass10612_4
private theorem n10612_0_0j10 : SpanFeatureComponent (atomOwner ⟨10612,by decide⟩) 137 (⟨949969,1382400,by decide,by decide⟩ : ℚ) (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10612_valid endpointValue10613_valid endpointPass10612_10
theorem atomReplay10612 : Numerics.SpanFeatureBounds (atomOwner ⟨10612,by decide⟩) (atomSpan ⟨10612,by decide⟩) (atomLeft ⟨10612,by decide⟩) (atomRight ⟨10612,by decide⟩) := by
  have hs : atomSpan ⟨10612,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10612,by decide⟩ = (⟨949969,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10612,by decide⟩ = (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10612_0_0j0
  · exact n10612_0_0j1
  · exact n10612_0_0j2
  · exact n10612_0_0j3
  · exact n10612_0_0j4
  · exact n10612_0_0j5
  · exact n10612_0_0j6
  · exact n10612_0_0j7
  · exact n10612_0_0j8
  · exact n10612_0_0j9
  · exact n10612_0_0j10
private theorem n10613_0_0j0 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t0
private theorem n10613_0_0j1 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t1
private theorem n10613_0_0j2 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t2
private theorem n10613_0_0j3 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t3
private theorem n10613_0_0j5 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t5
private theorem n10613_0_0j6 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10613_0_0v (fun _ => activeSpan137) n10613_0_0t6
private theorem n10613_0_0j7 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t7
private theorem n10613_0_0j8 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t8
private theorem n10613_0_0j9 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10613_0_0v (by simp) n10613_0_0t9
private theorem n10613_0_0j4 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10613_valid endpointValue10614_valid endpointPass10613_4
private theorem n10613_0_0j10 : SpanFeatureComponent (atomOwner ⟨10613,by decide⟩) 137 (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) (⟨28823577,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10613_valid endpointValue10614_valid endpointPass10613_10
theorem atomReplay10613 : Numerics.SpanFeatureBounds (atomOwner ⟨10613,by decide⟩) (atomSpan ⟨10613,by decide⟩) (atomLeft ⟨10613,by decide⟩) (atomRight ⟨10613,by decide⟩) := by
  have hs : atomSpan ⟨10613,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10613,by decide⟩ = (⟨31129023583,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10613,by decide⟩ = (⟨28823577,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10613_0_0j0
  · exact n10613_0_0j1
  · exact n10613_0_0j2
  · exact n10613_0_0j3
  · exact n10613_0_0j4
  · exact n10613_0_0j5
  · exact n10613_0_0j6
  · exact n10613_0_0j7
  · exact n10613_0_0j8
  · exact n10613_0_0j9
  · exact n10613_0_0j10
private theorem n10614_0_0j0 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t0
private theorem n10614_0_0j1 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t1
private theorem n10614_0_0j2 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t2
private theorem n10614_0_0j3 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t3
private theorem n10614_0_0j5 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t5
private theorem n10614_0_0j6 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10614_0_0v (fun _ => activeSpan137) n10614_0_0t6
private theorem n10614_0_0j7 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t7
private theorem n10614_0_0j8 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t8
private theorem n10614_0_0j9 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10614_0_0v (by simp) n10614_0_0t9
private theorem n10614_0_0j4 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10614_valid endpointValue10615_valid endpointPass10614_4
private theorem n10614_0_0j10 : SpanFeatureComponent (atomOwner ⟨10614,by decide⟩) 137 (⟨28823577,41943040,by decide,by decide⟩ : ℚ) (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10614_valid endpointValue10615_valid endpointPass10614_10
theorem atomReplay10614 : Numerics.SpanFeatureBounds (atomOwner ⟨10614,by decide⟩) (atomSpan ⟨10614,by decide⟩) (atomLeft ⟨10614,by decide⟩) (atomRight ⟨10614,by decide⟩) := by
  have hs : atomSpan ⟨10614,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10614,by decide⟩ = (⟨28823577,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10614,by decide⟩ = (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10614_0_0j0
  · exact n10614_0_0j1
  · exact n10614_0_0j2
  · exact n10614_0_0j3
  · exact n10614_0_0j4
  · exact n10614_0_0j5
  · exact n10614_0_0j6
  · exact n10614_0_0j7
  · exact n10614_0_0j8
  · exact n10614_0_0j9
  · exact n10614_0_0j10
private theorem n10615_0_0j0 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t0
private theorem n10615_0_0j1 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t1
private theorem n10615_0_0j2 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t2
private theorem n10615_0_0j3 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t3
private theorem n10615_0_0j5 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t5
private theorem n10615_0_0j6 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10615_0_0v (fun _ => activeSpan137) n10615_0_0t6
private theorem n10615_0_0j7 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t7
private theorem n10615_0_0j8 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t8
private theorem n10615_0_0j9 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10615_0_0v (by simp) n10615_0_0t9
private theorem n10615_0_0j4 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10615_valid endpointValue10616_valid endpointPass10615_4
private theorem n10615_0_0j10 : SpanFeatureComponent (atomOwner ⟨10615,by decide⟩) 137 (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) (⟨486411607,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10615_valid endpointValue10616_valid endpointPass10615_10
theorem atomReplay10615 : Numerics.SpanFeatureBounds (atomOwner ⟨10615,by decide⟩) (atomSpan ⟨10615,by decide⟩) (atomLeft ⟨10615,by decide⟩) (atomRight ⟨10615,by decide⟩) := by
  have hs : atomSpan ⟨10615,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10615,by decide⟩ = (⟨31129902917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10615,by decide⟩ = (⟨486411607,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10615_0_0j0
  · exact n10615_0_0j1
  · exact n10615_0_0j2
  · exact n10615_0_0j3
  · exact n10615_0_0j4
  · exact n10615_0_0j5
  · exact n10615_0_0j6
  · exact n10615_0_0j7
  · exact n10615_0_0j8
  · exact n10615_0_0j9
  · exact n10615_0_0j10
private theorem n10616_0_0j0 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t0
private theorem n10616_0_0j1 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t1
private theorem n10616_0_0j2 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t2
private theorem n10616_0_0j3 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t3
private theorem n10616_0_0j5 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t5
private theorem n10616_0_0j6 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10616_0_0v (fun _ => activeSpan137) n10616_0_0t6
private theorem n10616_0_0j7 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t7
private theorem n10616_0_0j8 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t8
private theorem n10616_0_0j9 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10616_0_0v (by simp) n10616_0_0t9
private theorem n10616_0_0j4 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10616_valid endpointValue10617_valid endpointPass10616_4
private theorem n10616_0_0j10 : SpanFeatureComponent (atomOwner ⟨10616,by decide⟩) 137 (⟨486411607,707788800,by decide,by decide⟩ : ℚ) (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10616_valid endpointValue10617_valid endpointPass10616_10
theorem atomReplay10616 : Numerics.SpanFeatureBounds (atomOwner ⟨10616,by decide⟩) (atomSpan ⟨10616,by decide⟩) (atomLeft ⟨10616,by decide⟩) (atomRight ⟨10616,by decide⟩) := by
  have hs : atomSpan ⟨10616,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10616,by decide⟩ = (⟨486411607,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10616,by decide⟩ = (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10616_0_0j0
  · exact n10616_0_0j1
  · exact n10616_0_0j2
  · exact n10616_0_0j3
  · exact n10616_0_0j4
  · exact n10616_0_0j5
  · exact n10616_0_0j6
  · exact n10616_0_0j7
  · exact n10616_0_0j8
  · exact n10616_0_0j9
  · exact n10616_0_0j10
private theorem n10617_0_0j0 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t0
private theorem n10617_0_0j1 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t1
private theorem n10617_0_0j2 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t2
private theorem n10617_0_0j3 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t3
private theorem n10617_0_0j5 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t5
private theorem n10617_0_0j6 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10617_0_0v (fun _ => activeSpan137) n10617_0_0t6
private theorem n10617_0_0j7 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t7
private theorem n10617_0_0j8 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t8
private theorem n10617_0_0j9 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10617_0_0v (by simp) n10617_0_0t9
private theorem n10617_0_0j4 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10617_valid endpointValue10618_valid endpointPass10617_4
private theorem n10617_0_0j10 : SpanFeatureComponent (atomOwner ⟨10617,by decide⟩) 137 (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10617_valid endpointValue10618_valid endpointPass10617_10
theorem atomReplay10617 : Numerics.SpanFeatureBounds (atomOwner ⟨10617,by decide⟩) (atomSpan ⟨10617,by decide⟩) (atomLeft ⟨10617,by decide⟩) (atomRight ⟨10617,by decide⟩) := by
  have hs : atomSpan ⟨10617,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10617,by decide⟩ = (⟨1152991961,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10617,by decide⟩ = (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10617_0_0j0
  · exact n10617_0_0j1
  · exact n10617_0_0j2
  · exact n10617_0_0j3
  · exact n10617_0_0j4
  · exact n10617_0_0j5
  · exact n10617_0_0j6
  · exact n10617_0_0j7
  · exact n10617_0_0j8
  · exact n10617_0_0j9
  · exact n10617_0_0j10
private theorem n10618_0_0j0 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t0
private theorem n10618_0_0j1 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t1
private theorem n10618_0_0j2 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t2
private theorem n10618_0_0j3 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t3
private theorem n10618_0_0j5 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t5
private theorem n10618_0_0j6 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10618_0_0v (fun _ => activeSpan137) n10618_0_0t6
private theorem n10618_0_0j7 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t7
private theorem n10618_0_0j8 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t8
private theorem n10618_0_0j9 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10618_0_0v (by simp) n10618_0_0t9
private theorem n10618_0_0j4 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10618_valid endpointValue10619_valid endpointPass10618_4
private theorem n10618_0_0j10 : SpanFeatureComponent (atomOwner ⟨10618,by decide⟩) 137 (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10618_valid endpointValue10619_valid endpointPass10618_10
theorem atomReplay10618 : Numerics.SpanFeatureBounds (atomOwner ⟨10618,by decide⟩) (atomSpan ⟨10618,by decide⟩) (atomLeft ⟨10618,by decide⟩) (atomRight ⟨10618,by decide⟩) := by
  have hs : atomSpan ⟨10618,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10618,by decide⟩ = (⟨3891402901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10618,by decide⟩ = (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10618_0_0j0
  · exact n10618_0_0j1
  · exact n10618_0_0j2
  · exact n10618_0_0j3
  · exact n10618_0_0j4
  · exact n10618_0_0j5
  · exact n10618_0_0j6
  · exact n10618_0_0j7
  · exact n10618_0_0j8
  · exact n10618_0_0j9
  · exact n10618_0_0j10
private theorem n10619_0_0j0 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t0
private theorem n10619_0_0j1 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t1
private theorem n10619_0_0j2 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t2
private theorem n10619_0_0j3 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t3
private theorem n10619_0_0j5 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t5
private theorem n10619_0_0j6 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10619_0_0v (fun _ => activeSpan137) n10619_0_0t6
private theorem n10619_0_0j7 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t7
private theorem n10619_0_0j8 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t8
private theorem n10619_0_0j9 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10619_0_0v (by simp) n10619_0_0t9
private theorem n10619_0_0j4 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10619_valid endpointValue10620_valid endpointPass10619_4
private theorem n10619_0_0j10 : SpanFeatureComponent (atomOwner ⟨10619,by decide⟩) 137 (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) (⟨2252033,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10619_valid endpointValue10620_valid endpointPass10619_10
theorem atomReplay10619 : Numerics.SpanFeatureBounds (atomOwner ⟨10619,by decide⟩) (atomSpan ⟨10619,by decide⟩) (atomLeft ⟨10619,by decide⟩) (atomRight ⟨10619,by decide⟩) := by
  have hs : atomSpan ⟨10619,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10619,by decide⟩ = (⟨1245266545,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10619,by decide⟩ = (⟨2252033,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10619_0_0j0
  · exact n10619_0_0j1
  · exact n10619_0_0j2
  · exact n10619_0_0j3
  · exact n10619_0_0j4
  · exact n10619_0_0j5
  · exact n10619_0_0j6
  · exact n10619_0_0j7
  · exact n10619_0_0j8
  · exact n10619_0_0j9
  · exact n10619_0_0j10
private theorem n10620_0_0j0 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t0
private theorem n10620_0_0j1 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t1
private theorem n10620_0_0j2 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t2
private theorem n10620_0_0j3 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t3
private theorem n10620_0_0j5 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t5
private theorem n10620_0_0j6 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10620_0_0v (fun _ => activeSpan137) n10620_0_0t6
private theorem n10620_0_0j7 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t7
private theorem n10620_0_0j8 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t8
private theorem n10620_0_0j9 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10620_0_0v (by simp) n10620_0_0t9
private theorem n10620_0_0j4 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10620_valid endpointValue10621_valid endpointPass10620_4
private theorem n10620_0_0j10 : SpanFeatureComponent (atomOwner ⟨10620,by decide⟩) 137 (⟨2252033,3276800,by decide,by decide⟩ : ℚ) (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10620_valid endpointValue10621_valid endpointPass10620_10
theorem atomReplay10620 : Numerics.SpanFeatureBounds (atomOwner ⟨10620,by decide⟩) (atomSpan ⟨10620,by decide⟩) (atomLeft ⟨10620,by decide⟩) (atomRight ⟨10620,by decide⟩) := by
  have hs : atomSpan ⟨10620,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10620,by decide⟩ = (⟨2252033,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10620,by decide⟩ = (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10620_0_0j0
  · exact n10620_0_0j1
  · exact n10620_0_0j2
  · exact n10620_0_0j3
  · exact n10620_0_0j4
  · exact n10620_0_0j5
  · exact n10620_0_0j6
  · exact n10620_0_0j7
  · exact n10620_0_0j8
  · exact n10620_0_0j9
  · exact n10620_0_0j10
private theorem n10621_0_0j0 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t0
private theorem n10621_0_0j1 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t1
private theorem n10621_0_0j2 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t2
private theorem n10621_0_0j3 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t3
private theorem n10621_0_0j5 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t5
private theorem n10621_0_0j6 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10621_0_0v (fun _ => activeSpan137) n10621_0_0t6
private theorem n10621_0_0j7 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t7
private theorem n10621_0_0j8 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t8
private theorem n10621_0_0j9 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10621_0_0v (by simp) n10621_0_0t9
private theorem n10621_0_0j4 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10621_valid endpointValue10622_valid endpointPass10621_4
private theorem n10621_0_0j10 : SpanFeatureComponent (atomOwner ⟨10621,by decide⟩) 137 (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10621_valid endpointValue10622_valid endpointPass10621_10
theorem atomReplay10621 : Numerics.SpanFeatureBounds (atomOwner ⟨10621,by decide⟩) (atomSpan ⟨10621,by decide⟩) (atomLeft ⟨10621,by decide⟩) (atomRight ⟨10621,by decide⟩) := by
  have hs : atomSpan ⟨10621,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10621,by decide⟩ = (⟨31132544903,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10621,by decide⟩ = (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10621_0_0j0
  · exact n10621_0_0j1
  · exact n10621_0_0j2
  · exact n10621_0_0j3
  · exact n10621_0_0j4
  · exact n10621_0_0j5
  · exact n10621_0_0j6
  · exact n10621_0_0j7
  · exact n10621_0_0j8
  · exact n10621_0_0j9
  · exact n10621_0_0j10
private theorem n10622_0_0j0 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t0
private theorem n10622_0_0j1 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t1
private theorem n10622_0_0j2 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t2
private theorem n10622_0_0j3 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t3
private theorem n10622_0_0j5 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t5
private theorem n10622_0_0j6 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10622_0_0v (fun _ => activeSpan137) n10622_0_0t6
private theorem n10622_0_0j7 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t7
private theorem n10622_0_0j8 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t8
private theorem n10622_0_0j9 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10622_0_0v (by simp) n10622_0_0t9
private theorem n10622_0_0j4 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10622_valid endpointValue10623_valid endpointPass10622_4
private theorem n10622_0_0j10 : SpanFeatureComponent (atomOwner ⟨10622,by decide⟩) 137 (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10622_valid endpointValue10623_valid endpointPass10622_10
theorem atomReplay10622 : Numerics.SpanFeatureBounds (atomOwner ⟨10622,by decide⟩) (atomSpan ⟨10622,by decide⟩) (atomLeft ⟨10622,by decide⟩) (atomRight ⟨10622,by decide⟩) := by
  have hs : atomSpan ⟨10622,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10622,by decide⟩ = (⟨3891623219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10622,by decide⟩ = (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10622_0_0j0
  · exact n10622_0_0j1
  · exact n10622_0_0j2
  · exact n10622_0_0j3
  · exact n10622_0_0j4
  · exact n10622_0_0j5
  · exact n10622_0_0j6
  · exact n10622_0_0j7
  · exact n10622_0_0j8
  · exact n10622_0_0j9
  · exact n10622_0_0j10
private theorem n10623_0_0j0 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t0
private theorem n10623_0_0j1 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t1
private theorem n10623_0_0j2 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t2
private theorem n10623_0_0j3 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t3
private theorem n10623_0_0j5 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t5
private theorem n10623_0_0j6 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10623_0_0v (fun _ => activeSpan137) n10623_0_0t6
private theorem n10623_0_0j7 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t7
private theorem n10623_0_0j8 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t8
private theorem n10623_0_0j9 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10623_0_0v (by simp) n10623_0_0t9
private theorem n10623_0_0j4 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10623_valid endpointValue10624_valid endpointPass10623_4
private theorem n10623_0_0j10 : SpanFeatureComponent (atomOwner ⟨10623,by decide⟩) 137 (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) (⟨97293337,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10623_valid endpointValue10624_valid endpointPass10623_10
theorem atomReplay10623 : Numerics.SpanFeatureBounds (atomOwner ⟨10623,by decide⟩) (atomSpan ⟨10623,by decide⟩) (atomLeft ⟨10623,by decide⟩) (atomRight ⟨10623,by decide⟩) := by
  have hs : atomSpan ⟨10623,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10623,by decide⟩ = (⟨1153089879,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10623,by decide⟩ = (⟨97293337,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10623_0_0j0
  · exact n10623_0_0j1
  · exact n10623_0_0j2
  · exact n10623_0_0j3
  · exact n10623_0_0j4
  · exact n10623_0_0j5
  · exact n10623_0_0j6
  · exact n10623_0_0j7
  · exact n10623_0_0j8
  · exact n10623_0_0j9
  · exact n10623_0_0j10

theorem replayPart331 : CoversIndices AtomReplayed 10592 10624 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10592 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10592
  · intro h
    exact atomReplay10593
  · intro h
    exact atomReplay10594
  · intro h
    exact atomReplay10595
  · intro h
    exact atomReplay10596
  · intro h
    exact atomReplay10597
  · intro h
    exact atomReplay10598
  · intro h
    exact atomReplay10599
  · intro h
    exact atomReplay10600
  · intro h
    exact atomReplay10601
  · intro h
    exact atomReplay10602
  · intro h
    exact atomReplay10603
  · intro h
    exact atomReplay10604
  · intro h
    exact atomReplay10605
  · intro h
    exact atomReplay10606
  · intro h
    exact atomReplay10607
  · intro h
    exact atomReplay10608
  · intro h
    exact atomReplay10609
  · intro h
    exact atomReplay10610
  · intro h
    exact atomReplay10611
  · intro h
    exact atomReplay10612
  · intro h
    exact atomReplay10613
  · intro h
    exact atomReplay10614
  · intro h
    exact atomReplay10615
  · intro h
    exact atomReplay10616
  · intro h
    exact atomReplay10617
  · intro h
    exact atomReplay10618
  · intro h
    exact atomReplay10619
  · intro h
    exact atomReplay10620
  · intro h
    exact atomReplay10621
  · intro h
    exact atomReplay10622
  · intro h
    exact atomReplay10623
end Frankl.CertificateFeature
