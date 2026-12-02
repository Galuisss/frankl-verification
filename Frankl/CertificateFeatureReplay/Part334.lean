import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part334
import Frankl.CertificateFeatureReplay.Part332
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10688_0_0j0 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t0
private theorem n10688_0_0j1 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t1
private theorem n10688_0_0j2 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t2
private theorem n10688_0_0j3 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t3
private theorem n10688_0_0j5 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t5
private theorem n10688_0_0j6 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10688_0_0v (fun _ => activeSpan137) n10688_0_0t6
private theorem n10688_0_0j7 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t7
private theorem n10688_0_0j8 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t8
private theorem n10688_0_0j9 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10688_0_0v (by simp) n10688_0_0t9
private theorem n10688_0_0j4 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10688_valid endpointValue10689_valid endpointPass10688_4
private theorem n10688_0_0j10 : SpanFeatureComponent (atomOwner ⟨10688,by decide⟩) 137 (⟨486907597,707788800,by decide,by decide⟩ : ℚ) (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10688_valid endpointValue10689_valid endpointPass10688_10
theorem atomReplay10688 : Numerics.SpanFeatureBounds (atomOwner ⟨10688,by decide⟩) (atomSpan ⟨10688,by decide⟩) (atomLeft ⟨10688,by decide⟩) (atomRight ⟨10688,by decide⟩) := by
  have hs : atomSpan ⟨10688,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10688,by decide⟩ = (⟨486907597,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10688,by decide⟩ = (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10688_0_0j0
  · exact n10688_0_0j1
  · exact n10688_0_0j2
  · exact n10688_0_0j3
  · exact n10688_0_0j4
  · exact n10688_0_0j5
  · exact n10688_0_0j6
  · exact n10688_0_0j7
  · exact n10688_0_0j8
  · exact n10688_0_0j9
  · exact n10688_0_0j10
private theorem n10689_0_0j0 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t0
private theorem n10689_0_0j1 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t1
private theorem n10689_0_0j2 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t2
private theorem n10689_0_0j3 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t3
private theorem n10689_0_0j5 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t5
private theorem n10689_0_0j6 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10689_0_0v (fun _ => activeSpan137) n10689_0_0t6
private theorem n10689_0_0j7 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t7
private theorem n10689_0_0j8 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t8
private theorem n10689_0_0j9 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10689_0_0v (by simp) n10689_0_0t9
private theorem n10689_0_0j4 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10689_valid endpointValue10690_valid endpointPass10689_4
private theorem n10689_0_0j10 : SpanFeatureComponent (atomOwner ⟨10689,by decide⟩) 137 (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) (⟨281791,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10689_valid endpointValue10690_valid endpointPass10689_10
theorem atomReplay10689 : Numerics.SpanFeatureBounds (atomOwner ⟨10689,by decide⟩) (atomSpan ⟨10689,by decide⟩) (atomLeft ⟨10689,by decide⟩) (atomRight ⟨10689,by decide⟩) := by
  have hs : atomSpan ⟨10689,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10689,by decide⟩ = (⟨3895369849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10689,by decide⟩ = (⟨281791,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10689_0_0j0
  · exact n10689_0_0j1
  · exact n10689_0_0j2
  · exact n10689_0_0j3
  · exact n10689_0_0j4
  · exact n10689_0_0j5
  · exact n10689_0_0j6
  · exact n10689_0_0j7
  · exact n10689_0_0j8
  · exact n10689_0_0j9
  · exact n10689_0_0j10
private theorem n10690_0_0j0 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t0
private theorem n10690_0_0j1 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t1
private theorem n10690_0_0j2 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t2
private theorem n10690_0_0j3 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t3
private theorem n10690_0_0j5 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t5
private theorem n10690_0_0j6 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10690_0_0v (fun _ => activeSpan137) n10690_0_0t6
private theorem n10690_0_0j7 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t7
private theorem n10690_0_0j8 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t8
private theorem n10690_0_0j9 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10690_0_0v (by simp) n10690_0_0t9
private theorem n10690_0_0j4 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10690_valid endpointValue10691_valid endpointPass10690_4
private theorem n10690_0_0j10 : SpanFeatureComponent (atomOwner ⟨10690,by decide⟩) 137 (⟨281791,409600,by decide,by decide⟩ : ℚ) (⟨155823503,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10690_valid endpointValue10691_valid endpointPass10690_10
theorem atomReplay10690 : Numerics.SpanFeatureBounds (atomOwner ⟨10690,by decide⟩) (atomSpan ⟨10690,by decide⟩) (atomLeft ⟨10690,by decide⟩) (atomRight ⟨10690,by decide⟩) := by
  have hs : atomSpan ⟨10690,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10690,by decide⟩ = (⟨281791,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10690,by decide⟩ = (⟨155823503,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10690_0_0j0
  · exact n10690_0_0j1
  · exact n10690_0_0j2
  · exact n10690_0_0j3
  · exact n10690_0_0j4
  · exact n10690_0_0j5
  · exact n10690_0_0j6
  · exact n10690_0_0j7
  · exact n10690_0_0j8
  · exact n10690_0_0j9
  · exact n10690_0_0j10
private theorem n10691_0_0j0 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t0
private theorem n10691_0_0j1 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t1
private theorem n10691_0_0j2 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t2
private theorem n10691_0_0j3 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t3
private theorem n10691_0_0j5 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t5
private theorem n10691_0_0j6 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10691_0_0v (fun _ => activeSpan137) n10691_0_0t6
private theorem n10691_0_0j7 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t7
private theorem n10691_0_0j8 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t8
private theorem n10691_0_0j9 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10691_0_0v (by simp) n10691_0_0t9
private theorem n10691_0_0j4 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10691_valid endpointValue10692_valid endpointPass10691_4
private theorem n10691_0_0j10 : SpanFeatureComponent (atomOwner ⟨10691,by decide⟩) 137 (⟨155823503,226492416,by decide,by decide⟩ : ℚ) (⟨486962027,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10691_valid endpointValue10692_valid endpointPass10691_10
theorem atomReplay10691 : Numerics.SpanFeatureBounds (atomOwner ⟨10691,by decide⟩) (atomSpan ⟨10691,by decide⟩) (atomLeft ⟨10691,by decide⟩) (atomRight ⟨10691,by decide⟩) := by
  have hs : atomSpan ⟨10691,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10691,by decide⟩ = (⟨155823503,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10691,by decide⟩ = (⟨486962027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10691_0_0j0
  · exact n10691_0_0j1
  · exact n10691_0_0j2
  · exact n10691_0_0j3
  · exact n10691_0_0j4
  · exact n10691_0_0j5
  · exact n10691_0_0j6
  · exact n10691_0_0j7
  · exact n10691_0_0j8
  · exact n10691_0_0j9
  · exact n10691_0_0j10
private theorem n10692_0_0j0 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t0
private theorem n10692_0_0j1 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t1
private theorem n10692_0_0j2 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t2
private theorem n10692_0_0j3 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t3
private theorem n10692_0_0j5 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t5
private theorem n10692_0_0j6 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10692_0_0v (fun _ => activeSpan137) n10692_0_0t6
private theorem n10692_0_0j7 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t7
private theorem n10692_0_0j8 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t8
private theorem n10692_0_0j9 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10692_0_0v (by simp) n10692_0_0t9
private theorem n10692_0_0j4 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10692_valid endpointValue10693_valid endpointPass10692_4
private theorem n10692_0_0j10 : SpanFeatureComponent (atomOwner ⟨10692,by decide⟩) 137 (⟨486962027,707788800,by decide,by decide⟩ : ℚ) (⟨144289063,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10692_valid endpointValue10693_valid endpointPass10692_10
theorem atomReplay10692 : Numerics.SpanFeatureBounds (atomOwner ⟨10692,by decide⟩) (atomSpan ⟨10692,by decide⟩) (atomLeft ⟨10692,by decide⟩) (atomRight ⟨10692,by decide⟩) := by
  have hs : atomSpan ⟨10692,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10692,by decide⟩ = (⟨486962027,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10692,by decide⟩ = (⟨144289063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10692_0_0j0
  · exact n10692_0_0j1
  · exact n10692_0_0j2
  · exact n10692_0_0j3
  · exact n10692_0_0j4
  · exact n10692_0_0j5
  · exact n10692_0_0j6
  · exact n10692_0_0j7
  · exact n10692_0_0j8
  · exact n10692_0_0j9
  · exact n10692_0_0j10
private theorem n10693_0_0j0 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t0
private theorem n10693_0_0j1 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t1
private theorem n10693_0_0j2 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t2
private theorem n10693_0_0j3 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t3
private theorem n10693_0_0j5 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t5
private theorem n10693_0_0j6 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10693_0_0v (fun _ => activeSpan137) n10693_0_0t6
private theorem n10693_0_0j7 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t7
private theorem n10693_0_0j8 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t8
private theorem n10693_0_0j9 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10693_0_0v (by simp) n10693_0_0t9
private theorem n10693_0_0j4 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10693_valid endpointValue10694_valid endpointPass10693_4
private theorem n10693_0_0j10 : SpanFeatureComponent (atomOwner ⟨10693,by decide⟩) 137 (⟨144289063,209715200,by decide,by decide⟩ : ℚ) (⟨60873641,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10693_valid endpointValue10694_valid endpointPass10693_10
theorem atomReplay10693 : Numerics.SpanFeatureBounds (atomOwner ⟨10693,by decide⟩) (atomSpan ⟨10693,by decide⟩) (atomLeft ⟨10693,by decide⟩) (atomRight ⟨10693,by decide⟩) := by
  have hs : atomSpan ⟨10693,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10693,by decide⟩ = (⟨144289063,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10693,by decide⟩ = (⟨60873641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10693_0_0j0
  · exact n10693_0_0j1
  · exact n10693_0_0j2
  · exact n10693_0_0j3
  · exact n10693_0_0j4
  · exact n10693_0_0j5
  · exact n10693_0_0j6
  · exact n10693_0_0j7
  · exact n10693_0_0j8
  · exact n10693_0_0j9
  · exact n10693_0_0j10
private theorem n10694_0_0j0 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t0
private theorem n10694_0_0j1 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t1
private theorem n10694_0_0j2 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t2
private theorem n10694_0_0j3 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t3
private theorem n10694_0_0j5 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t5
private theorem n10694_0_0j6 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10694_0_0v (fun _ => activeSpan137) n10694_0_0t6
private theorem n10694_0_0j7 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t7
private theorem n10694_0_0j8 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t8
private theorem n10694_0_0j9 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10694_0_0v (by simp) n10694_0_0t9
private theorem n10694_0_0j4 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10694_valid endpointValue10695_valid endpointPass10694_4
private theorem n10694_0_0j10 : SpanFeatureComponent (atomOwner ⟨10694,by decide⟩) 137 (⟨60873641,88473600,by decide,by decide⟩ : ℚ) (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10694_valid endpointValue10695_valid endpointPass10694_10
theorem atomReplay10694 : Numerics.SpanFeatureBounds (atomOwner ⟨10694,by decide⟩) (atomSpan ⟨10694,by decide⟩) (atomLeft ⟨10694,by decide⟩) (atomRight ⟨10694,by decide⟩) := by
  have hs : atomSpan ⟨10694,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10694,by decide⟩ = (⟨60873641,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10694,by decide⟩ = (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10694_0_0j0
  · exact n10694_0_0j1
  · exact n10694_0_0j2
  · exact n10694_0_0j3
  · exact n10694_0_0j4
  · exact n10694_0_0j5
  · exact n10694_0_0j6
  · exact n10694_0_0j7
  · exact n10694_0_0j8
  · exact n10694_0_0j9
  · exact n10694_0_0j10
private theorem n10695_0_0j0 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t0
private theorem n10695_0_0j1 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t1
private theorem n10695_0_0j2 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t2
private theorem n10695_0_0j3 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t3
private theorem n10695_0_0j5 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t5
private theorem n10695_0_0j6 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10695_0_0v (fun _ => activeSpan137) n10695_0_0t6
private theorem n10695_0_0j7 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t7
private theorem n10695_0_0j8 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t8
private theorem n10695_0_0j9 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10695_0_0v (by simp) n10695_0_0t9
private theorem n10695_0_0j4 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10695_valid endpointValue10696_valid endpointPass10695_4
private theorem n10695_0_0j10 : SpanFeatureComponent (atomOwner ⟨10695,by decide⟩) 137 (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) (⟨3607527,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10695_valid endpointValue10696_valid endpointPass10695_10
theorem atomReplay10695 : Numerics.SpanFeatureBounds (atomOwner ⟨10695,by decide⟩) (atomSpan ⟨10695,by decide⟩) (atomLeft ⟨10695,by decide⟩) (atomRight ⟨10695,by decide⟩) := by
  have hs : atomSpan ⟨10695,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10695,by decide⟩ = (⟨3896021179,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10695,by decide⟩ = (⟨3607527,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10695_0_0j0
  · exact n10695_0_0j1
  · exact n10695_0_0j2
  · exact n10695_0_0j3
  · exact n10695_0_0j4
  · exact n10695_0_0j5
  · exact n10695_0_0j6
  · exact n10695_0_0j7
  · exact n10695_0_0j8
  · exact n10695_0_0j9
  · exact n10695_0_0j10
private theorem n10696_0_0j0 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t0
private theorem n10696_0_0j1 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t1
private theorem n10696_0_0j2 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t2
private theorem n10696_0_0j3 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t3
private theorem n10696_0_0j5 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t5
private theorem n10696_0_0j6 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10696_0_0v (fun _ => activeSpan137) n10696_0_0t6
private theorem n10696_0_0j7 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t7
private theorem n10696_0_0j8 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t8
private theorem n10696_0_0j9 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10696_0_0v (by simp) n10696_0_0t9
private theorem n10696_0_0j4 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10696_valid endpointValue10697_valid endpointPass10696_4
private theorem n10696_0_0j10 : SpanFeatureComponent (atomOwner ⟨10696,by decide⟩) 137 (⟨3607527,5242880,by decide,by decide⟩ : ℚ) (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10696_valid endpointValue10697_valid endpointPass10696_10
theorem atomReplay10696 : Numerics.SpanFeatureBounds (atomOwner ⟨10696,by decide⟩) (atomSpan ⟨10696,by decide⟩) (atomLeft ⟨10696,by decide⟩) (atomRight ⟨10696,by decide⟩) := by
  have hs : atomSpan ⟨10696,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10696,by decide⟩ = (⟨3607527,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10696,by decide⟩ = (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10696_0_0j0
  · exact n10696_0_0j1
  · exact n10696_0_0j2
  · exact n10696_0_0j3
  · exact n10696_0_0j4
  · exact n10696_0_0j5
  · exact n10696_0_0j6
  · exact n10696_0_0j7
  · exact n10696_0_0j8
  · exact n10696_0_0j9
  · exact n10696_0_0j10
private theorem n10697_0_0j0 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t0
private theorem n10697_0_0j1 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t1
private theorem n10697_0_0j2 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t2
private theorem n10697_0_0j3 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t3
private theorem n10697_0_0j5 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t5
private theorem n10697_0_0j6 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10697_0_0v (fun _ => activeSpan137) n10697_0_0t6
private theorem n10697_0_0j7 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t7
private theorem n10697_0_0j8 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t8
private theorem n10697_0_0j9 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10697_0_0v (by simp) n10697_0_0t9
private theorem n10697_0_0j4 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10697_valid endpointValue10698_valid endpointPass10697_4
private theorem n10697_0_0j10 : SpanFeatureComponent (atomOwner ⟨10697,by decide⟩) 137 (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) (⟨118907,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10697_valid endpointValue10698_valid endpointPass10697_10
theorem atomReplay10697 : Numerics.SpanFeatureBounds (atomOwner ⟨10697,by decide⟩) (atomSpan ⟨10697,by decide⟩) (atomLeft ⟨10697,by decide⟩) (atomRight ⟨10697,by decide⟩) := by
  have hs : atomSpan ⟨10697,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10697,by decide⟩ = (⟨3896236961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10697,by decide⟩ = (⟨118907,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10697_0_0j0
  · exact n10697_0_0j1
  · exact n10697_0_0j2
  · exact n10697_0_0j3
  · exact n10697_0_0j4
  · exact n10697_0_0j5
  · exact n10697_0_0j6
  · exact n10697_0_0j7
  · exact n10697_0_0j8
  · exact n10697_0_0j9
  · exact n10697_0_0j10
private theorem n10698_0_0j0 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t0
private theorem n10698_0_0j1 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t1
private theorem n10698_0_0j2 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t2
private theorem n10698_0_0j3 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t3
private theorem n10698_0_0j5 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t5
private theorem n10698_0_0j6 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10698_0_0v (fun _ => activeSpan137) n10698_0_0t6
private theorem n10698_0_0j7 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t7
private theorem n10698_0_0j8 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t8
private theorem n10698_0_0j9 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10698_0_0v (by simp) n10698_0_0t9
private theorem n10698_0_0j4 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10698_valid endpointValue10699_valid endpointPass10698_4
private theorem n10698_0_0j10 : SpanFeatureComponent (atomOwner ⟨10698,by decide⟩) 137 (⟨118907,172800,by decide,by decide⟩ : ℚ) (⟨144313037,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10698_valid endpointValue10699_valid endpointPass10698_10
theorem atomReplay10698 : Numerics.SpanFeatureBounds (atomOwner ⟨10698,by decide⟩) (atomSpan ⟨10698,by decide⟩) (atomLeft ⟨10698,by decide⟩) (atomRight ⟨10698,by decide⟩) := by
  have hs : atomSpan ⟨10698,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10698,by decide⟩ = (⟨118907,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10698,by decide⟩ = (⟨144313037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10698_0_0j0
  · exact n10698_0_0j1
  · exact n10698_0_0j2
  · exact n10698_0_0j3
  · exact n10698_0_0j4
  · exact n10698_0_0j5
  · exact n10698_0_0j6
  · exact n10698_0_0j7
  · exact n10698_0_0j8
  · exact n10698_0_0j9
  · exact n10698_0_0j10
private theorem n10699_0_0j0 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t0
private theorem n10699_0_0j1 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t1
private theorem n10699_0_0j2 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t2
private theorem n10699_0_0j3 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t3
private theorem n10699_0_0j5 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t5
private theorem n10699_0_0j6 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10699_0_0v (fun _ => activeSpan137) n10699_0_0t6
private theorem n10699_0_0j7 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t7
private theorem n10699_0_0j8 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t8
private theorem n10699_0_0j9 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10699_0_0v (by simp) n10699_0_0t9
private theorem n10699_0_0j4 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10699_valid endpointValue10700_valid endpointPass10699_4
private theorem n10699_0_0j10 : SpanFeatureComponent (atomOwner ⟨10699,by decide⟩) 137 (⟨144313037,209715200,by decide,by decide⟩ : ℚ) (⟨487069903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10699_valid endpointValue10700_valid endpointPass10699_10
theorem atomReplay10699 : Numerics.SpanFeatureBounds (atomOwner ⟨10699,by decide⟩) (atomSpan ⟨10699,by decide⟩) (atomLeft ⟨10699,by decide⟩) (atomRight ⟨10699,by decide⟩) := by
  have hs : atomSpan ⟨10699,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10699,by decide⟩ = (⟨144313037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10699,by decide⟩ = (⟨487069903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10699_0_0j0
  · exact n10699_0_0j1
  · exact n10699_0_0j2
  · exact n10699_0_0j3
  · exact n10699_0_0j4
  · exact n10699_0_0j5
  · exact n10699_0_0j6
  · exact n10699_0_0j7
  · exact n10699_0_0j8
  · exact n10699_0_0j9
  · exact n10699_0_0j10
private theorem n10700_0_0j0 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t0
private theorem n10700_0_0j1 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t1
private theorem n10700_0_0j2 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t2
private theorem n10700_0_0j3 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t3
private theorem n10700_0_0j5 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t5
private theorem n10700_0_0j6 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10700_0_0v (fun _ => activeSpan137) n10700_0_0t6
private theorem n10700_0_0j7 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t7
private theorem n10700_0_0j8 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t8
private theorem n10700_0_0j9 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10700_0_0v (by simp) n10700_0_0t9
private theorem n10700_0_0j4 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10700_valid endpointValue10701_valid endpointPass10700_4
private theorem n10700_0_0j10 : SpanFeatureComponent (atomOwner ⟨10700,by decide⟩) 137 (⟨487069903,707788800,by decide,by decide⟩ : ℚ) (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10700_valid endpointValue10701_valid endpointPass10700_10
theorem atomReplay10700 : Numerics.SpanFeatureBounds (atomOwner ⟨10700,by decide⟩) (atomSpan ⟨10700,by decide⟩) (atomLeft ⟨10700,by decide⟩) (atomRight ⟨10700,by decide⟩) := by
  have hs : atomSpan ⟨10700,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10700,by decide⟩ = (⟨487069903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10700,by decide⟩ = (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10700_0_0j0
  · exact n10700_0_0j1
  · exact n10700_0_0j2
  · exact n10700_0_0j3
  · exact n10700_0_0j4
  · exact n10700_0_0j5
  · exact n10700_0_0j6
  · exact n10700_0_0j7
  · exact n10700_0_0j8
  · exact n10700_0_0j9
  · exact n10700_0_0j10
private theorem n10701_0_0j0 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t0
private theorem n10701_0_0j1 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t1
private theorem n10701_0_0j2 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t2
private theorem n10701_0_0j3 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t3
private theorem n10701_0_0j5 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t5
private theorem n10701_0_0j6 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10701_0_0v (fun _ => activeSpan137) n10701_0_0t6
private theorem n10701_0_0j7 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t7
private theorem n10701_0_0j8 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t8
private theorem n10701_0_0j9 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10701_0_0v (by simp) n10701_0_0t9
private theorem n10701_0_0j4 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10701_valid endpointValue10702_valid endpointPass10701_4
private theorem n10701_0_0j10 : SpanFeatureComponent (atomOwner ⟨10701,by decide⟩) 137 (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) (⟨2255077,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10701_valid endpointValue10702_valid endpointPass10701_10
theorem atomReplay10701 : Numerics.SpanFeatureBounds (atomOwner ⟨10701,by decide⟩) (atomSpan ⟨10701,by decide⟩) (atomLeft ⟨10701,by decide⟩) (atomRight ⟨10701,by decide⟩) := by
  have hs : atomSpan ⟨10701,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10701,by decide⟩ = (⟨779333249,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10701,by decide⟩ = (⟨2255077,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10701_0_0j0
  · exact n10701_0_0j1
  · exact n10701_0_0j2
  · exact n10701_0_0j3
  · exact n10701_0_0j4
  · exact n10701_0_0j5
  · exact n10701_0_0j6
  · exact n10701_0_0j7
  · exact n10701_0_0j8
  · exact n10701_0_0j9
  · exact n10701_0_0j10
private theorem n10702_0_0j0 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t0
private theorem n10702_0_0j1 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t1
private theorem n10702_0_0j2 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t2
private theorem n10702_0_0j3 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t3
private theorem n10702_0_0j5 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t5
private theorem n10702_0_0j6 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10702_0_0v (fun _ => activeSpan137) n10702_0_0t6
private theorem n10702_0_0j7 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t7
private theorem n10702_0_0j8 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t8
private theorem n10702_0_0j9 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10702_0_0v (by simp) n10702_0_0t9
private theorem n10702_0_0j4 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10702_valid endpointValue10703_valid endpointPass10702_4
private theorem n10702_0_0j10 : SpanFeatureComponent (atomOwner ⟨10702,by decide⟩) 137 (⟨2255077,3276800,by decide,by decide⟩ : ℚ) (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10702_valid endpointValue10703_valid endpointPass10702_10
theorem atomReplay10702 : Numerics.SpanFeatureBounds (atomOwner ⟨10702,by decide⟩) (atomSpan ⟨10702,by decide⟩) (atomLeft ⟨10702,by decide⟩) (atomRight ⟨10702,by decide⟩) := by
  have hs : atomSpan ⟨10702,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10702,by decide⟩ = (⟨2255077,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10702,by decide⟩ = (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10702_0_0j0
  · exact n10702_0_0j1
  · exact n10702_0_0j2
  · exact n10702_0_0j3
  · exact n10702_0_0j4
  · exact n10702_0_0j5
  · exact n10702_0_0j6
  · exact n10702_0_0j7
  · exact n10702_0_0j8
  · exact n10702_0_0j9
  · exact n10702_0_0j10
private theorem n10703_0_0j0 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t0
private theorem n10703_0_0j1 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t1
private theorem n10703_0_0j2 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t2
private theorem n10703_0_0j3 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t3
private theorem n10703_0_0j5 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t5
private theorem n10703_0_0j6 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10703_0_0v (fun _ => activeSpan137) n10703_0_0t6
private theorem n10703_0_0j7 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t7
private theorem n10703_0_0j8 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t8
private theorem n10703_0_0j9 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10703_0_0v (by simp) n10703_0_0t9
private theorem n10703_0_0j4 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10703_valid endpointValue10704_valid endpointPass10703_4
private theorem n10703_0_0j10 : SpanFeatureComponent (atomOwner ⟨10703,by decide⟩) 137 (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) (⟨487123253,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10703_valid endpointValue10704_valid endpointPass10703_10
theorem atomReplay10703 : Numerics.SpanFeatureBounds (atomOwner ⟨10703,by decide⟩) (atomSpan ⟨10703,by decide⟩) (atomLeft ⟨10703,by decide⟩) (atomRight ⟨10703,by decide⟩) := by
  have hs : atomSpan ⟨10703,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10703,by decide⟩ = (⟨3896879651,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10703,by decide⟩ = (⟨487123253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10703_0_0j0
  · exact n10703_0_0j1
  · exact n10703_0_0j2
  · exact n10703_0_0j3
  · exact n10703_0_0j4
  · exact n10703_0_0j5
  · exact n10703_0_0j6
  · exact n10703_0_0j7
  · exact n10703_0_0j8
  · exact n10703_0_0j9
  · exact n10703_0_0j10
private theorem n10704_0_0j0 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t0
private theorem n10704_0_0j1 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t1
private theorem n10704_0_0j2 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t2
private theorem n10704_0_0j3 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t3
private theorem n10704_0_0j5 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t5
private theorem n10704_0_0j6 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10704_0_0v (fun _ => activeSpan137) n10704_0_0t6
private theorem n10704_0_0j7 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t7
private theorem n10704_0_0j8 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t8
private theorem n10704_0_0j9 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10704_0_0v (by simp) n10704_0_0t9
private theorem n10704_0_0j4 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10704_valid endpointValue10705_valid endpointPass10704_4
private theorem n10704_0_0j10 : SpanFeatureComponent (atomOwner ⟨10704,by decide⟩) 137 (⟨487123253,707788800,by decide,by decide⟩ : ℚ) (⟨144336747,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10704_valid endpointValue10705_valid endpointPass10704_10
theorem atomReplay10704 : Numerics.SpanFeatureBounds (atomOwner ⟨10704,by decide⟩) (atomSpan ⟨10704,by decide⟩) (atomLeft ⟨10704,by decide⟩) (atomRight ⟨10704,by decide⟩) := by
  have hs : atomSpan ⟨10704,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10704,by decide⟩ = (⟨487123253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10704,by decide⟩ = (⟨144336747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10704_0_0j0
  · exact n10704_0_0j1
  · exact n10704_0_0j2
  · exact n10704_0_0j3
  · exact n10704_0_0j4
  · exact n10704_0_0j5
  · exact n10704_0_0j6
  · exact n10704_0_0j7
  · exact n10704_0_0j8
  · exact n10704_0_0j9
  · exact n10704_0_0j10
private theorem n10705_0_0j0 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t0
private theorem n10705_0_0j1 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t1
private theorem n10705_0_0j2 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t2
private theorem n10705_0_0j3 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t3
private theorem n10705_0_0j5 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t5
private theorem n10705_0_0j6 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10705_0_0v (fun _ => activeSpan137) n10705_0_0t6
private theorem n10705_0_0j7 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t7
private theorem n10705_0_0j8 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t8
private theorem n10705_0_0j9 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10705_0_0v (by simp) n10705_0_0t9
private theorem n10705_0_0j4 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10705_valid endpointValue10706_valid endpointPass10705_4
private theorem n10705_0_0j10 : SpanFeatureComponent (atomOwner ⟨10705,by decide⟩) 137 (⟨144336747,209715200,by decide,by decide⟩ : ℚ) (⟨1522343,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10705_valid endpointValue10706_valid endpointPass10705_10
theorem atomReplay10705 : Numerics.SpanFeatureBounds (atomOwner ⟨10705,by decide⟩) (atomSpan ⟨10705,by decide⟩) (atomLeft ⟨10705,by decide⟩) (atomRight ⟨10705,by decide⟩) := by
  have hs : atomSpan ⟨10705,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10705,by decide⟩ = (⟨144336747,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10705,by decide⟩ = (⟨1522343,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10705_0_0j0
  · exact n10705_0_0j1
  · exact n10705_0_0j2
  · exact n10705_0_0j3
  · exact n10705_0_0j4
  · exact n10705_0_0j5
  · exact n10705_0_0j6
  · exact n10705_0_0j7
  · exact n10705_0_0j8
  · exact n10705_0_0j9
  · exact n10705_0_0j10
private theorem n10706_0_0j0 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t0
private theorem n10706_0_0j1 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t1
private theorem n10706_0_0j2 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t2
private theorem n10706_0_0j3 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t3
private theorem n10706_0_0j5 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t5
private theorem n10706_0_0j6 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10706_0_0v (fun _ => activeSpan137) n10706_0_0t6
private theorem n10706_0_0j7 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t7
private theorem n10706_0_0j8 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t8
private theorem n10706_0_0j9 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10706_0_0v (by simp) n10706_0_0t9
private theorem n10706_0_0j4 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10706_valid endpointValue10707_valid endpointPass10706_4
private theorem n10706_0_0j10 : SpanFeatureComponent (atomOwner ⟨10706,by decide⟩) 137 (⟨1522343,2211840,by decide,by decide⟩ : ℚ) (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10706_valid endpointValue10707_valid endpointPass10706_10
theorem atomReplay10706 : Numerics.SpanFeatureBounds (atomOwner ⟨10706,by decide⟩) (atomSpan ⟨10706,by decide⟩) (atomLeft ⟨10706,by decide⟩) (atomRight ⟨10706,by decide⟩) := by
  have hs : atomSpan ⟨10706,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10706,by decide⟩ = (⟨1522343,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10706,by decide⟩ = (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10706_0_0j0
  · exact n10706_0_0j1
  · exact n10706_0_0j2
  · exact n10706_0_0j3
  · exact n10706_0_0j4
  · exact n10706_0_0j5
  · exact n10706_0_0j6
  · exact n10706_0_0j7
  · exact n10706_0_0j8
  · exact n10706_0_0j9
  · exact n10706_0_0j10
private theorem n10707_0_0j0 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t0
private theorem n10707_0_0j1 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t1
private theorem n10707_0_0j2 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t2
private theorem n10707_0_0j3 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t3
private theorem n10707_0_0j5 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t5
private theorem n10707_0_0j6 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10707_0_0v (fun _ => activeSpan137) n10707_0_0t6
private theorem n10707_0_0j7 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t7
private theorem n10707_0_0j8 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t8
private theorem n10707_0_0j9 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10707_0_0v (by simp) n10707_0_0t9
private theorem n10707_0_0j4 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10707_valid endpointValue10708_valid endpointPass10707_4
private theorem n10707_0_0j10 : SpanFeatureComponent (atomOwner ⟨10707,by decide⟩) 137 (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) (⟨18043561,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10707_valid endpointValue10708_valid endpointPass10707_10
theorem atomReplay10707 : Numerics.SpanFeatureBounds (atomOwner ⟨10707,by decide⟩) (atomSpan ⟨10707,by decide⟩) (atomLeft ⟨10707,by decide⟩) (atomRight ⟨10707,by decide⟩) := by
  have hs : atomSpan ⟨10707,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10707,by decide⟩ = (⟨3897303751,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10707,by decide⟩ = (⟨18043561,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10707_0_0j0
  · exact n10707_0_0j1
  · exact n10707_0_0j2
  · exact n10707_0_0j3
  · exact n10707_0_0j4
  · exact n10707_0_0j5
  · exact n10707_0_0j6
  · exact n10707_0_0j7
  · exact n10707_0_0j8
  · exact n10707_0_0j9
  · exact n10707_0_0j10
private theorem n10708_0_0j0 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t0
private theorem n10708_0_0j1 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t1
private theorem n10708_0_0j2 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t2
private theorem n10708_0_0j3 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t3
private theorem n10708_0_0j5 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t5
private theorem n10708_0_0j6 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10708_0_0v (fun _ => activeSpan137) n10708_0_0t6
private theorem n10708_0_0j7 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t7
private theorem n10708_0_0j8 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t8
private theorem n10708_0_0j9 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10708_0_0v (by simp) n10708_0_0t9
private theorem n10708_0_0j4 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10708_valid endpointValue10709_valid endpointPass10708_4
private theorem n10708_0_0j10 : SpanFeatureComponent (atomOwner ⟨10708,by decide⟩) 137 (⟨18043561,26214400,by decide,by decide⟩ : ℚ) (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10708_valid endpointValue10709_valid endpointPass10708_10
theorem atomReplay10708 : Numerics.SpanFeatureBounds (atomOwner ⟨10708,by decide⟩) (atomSpan ⟨10708,by decide⟩) (atomLeft ⟨10708,by decide⟩) (atomRight ⟨10708,by decide⟩) := by
  have hs : atomSpan ⟨10708,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10708,by decide⟩ = (⟨18043561,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10708,by decide⟩ = (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10708_0_0j0
  · exact n10708_0_0j1
  · exact n10708_0_0j2
  · exact n10708_0_0j3
  · exact n10708_0_0j4
  · exact n10708_0_0j5
  · exact n10708_0_0j6
  · exact n10708_0_0j7
  · exact n10708_0_0j8
  · exact n10708_0_0j9
  · exact n10708_0_0j10
private theorem n10709_0_0j0 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t0
private theorem n10709_0_0j1 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t1
private theorem n10709_0_0j2 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t2
private theorem n10709_0_0j3 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t3
private theorem n10709_0_0j5 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t5
private theorem n10709_0_0j6 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10709_0_0v (fun _ => activeSpan137) n10709_0_0t6
private theorem n10709_0_0j7 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t7
private theorem n10709_0_0j8 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t8
private theorem n10709_0_0j9 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10709_0_0v (by simp) n10709_0_0t9
private theorem n10709_0_0j4 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10709_valid endpointValue10710_valid endpointPass10709_4
private theorem n10709_0_0j10 : SpanFeatureComponent (atomOwner ⟨10709,by decide⟩) 137 (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) (⟨60900301,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10709_valid endpointValue10710_valid endpointPass10709_10
theorem atomReplay10709 : Numerics.SpanFeatureBounds (atomOwner ⟨10709,by decide⟩) (atomSpan ⟨10709,by decide⟩) (atomLeft ⟨10709,by decide⟩) (atomRight ⟨10709,by decide⟩) := by
  have hs : atomSpan ⟨10709,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10709,by decide⟩ = (⟨3897514349,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10709,by decide⟩ = (⟨60900301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10709_0_0j0
  · exact n10709_0_0j1
  · exact n10709_0_0j2
  · exact n10709_0_0j3
  · exact n10709_0_0j4
  · exact n10709_0_0j5
  · exact n10709_0_0j6
  · exact n10709_0_0j7
  · exact n10709_0_0j8
  · exact n10709_0_0j9
  · exact n10709_0_0j10
private theorem n10710_0_0j0 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t0
private theorem n10710_0_0j1 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t1
private theorem n10710_0_0j2 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t2
private theorem n10710_0_0j3 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t3
private theorem n10710_0_0j5 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t5
private theorem n10710_0_0j6 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10710_0_0v (fun _ => activeSpan137) n10710_0_0t6
private theorem n10710_0_0j7 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t7
private theorem n10710_0_0j8 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t8
private theorem n10710_0_0j9 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10710_0_0v (by simp) n10710_0_0t9
private theorem n10710_0_0j4 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10710_valid endpointValue10711_valid endpointPass10710_4
private theorem n10710_0_0j10 : SpanFeatureComponent (atomOwner ⟨10710,by decide⟩) 137 (⟨60900301,88473600,by decide,by decide⟩ : ℚ) (⟨28872029,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10710_valid endpointValue10711_valid endpointPass10710_10
theorem atomReplay10710 : Numerics.SpanFeatureBounds (atomOwner ⟨10710,by decide⟩) (atomSpan ⟨10710,by decide⟩) (atomLeft ⟨10710,by decide⟩) (atomRight ⟨10710,by decide⟩) := by
  have hs : atomSpan ⟨10710,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10710,by decide⟩ = (⟨60900301,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10710,by decide⟩ = (⟨28872029,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10710_0_0j0
  · exact n10710_0_0j1
  · exact n10710_0_0j2
  · exact n10710_0_0j3
  · exact n10710_0_0j4
  · exact n10710_0_0j5
  · exact n10710_0_0j6
  · exact n10710_0_0j7
  · exact n10710_0_0j8
  · exact n10710_0_0j9
  · exact n10710_0_0j10
private theorem n10711_0_0j0 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t0
private theorem n10711_0_0j1 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t1
private theorem n10711_0_0j2 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t2
private theorem n10711_0_0j3 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t3
private theorem n10711_0_0j5 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t5
private theorem n10711_0_0j6 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10711_0_0v (fun _ => activeSpan137) n10711_0_0t6
private theorem n10711_0_0j7 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t7
private theorem n10711_0_0j8 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t8
private theorem n10711_0_0j9 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10711_0_0v (by simp) n10711_0_0t9
private theorem n10711_0_0j4 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10711_valid endpointValue10712_valid endpointPass10711_4
private theorem n10711_0_0j10 : SpanFeatureComponent (atomOwner ⟨10711,by decide⟩) 137 (⟨28872029,41943040,by decide,by decide⟩ : ℚ) (⟨487228537,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10711_valid endpointValue10712_valid endpointPass10711_10
theorem atomReplay10711 : Numerics.SpanFeatureBounds (atomOwner ⟨10711,by decide⟩) (atomSpan ⟨10711,by decide⟩) (atomLeft ⟨10711,by decide⟩) (atomRight ⟨10711,by decide⟩) := by
  have hs : atomSpan ⟨10711,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10711,by decide⟩ = (⟨28872029,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10711,by decide⟩ = (⟨487228537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10711_0_0j0
  · exact n10711_0_0j1
  · exact n10711_0_0j2
  · exact n10711_0_0j3
  · exact n10711_0_0j4
  · exact n10711_0_0j5
  · exact n10711_0_0j6
  · exact n10711_0_0j7
  · exact n10711_0_0j8
  · exact n10711_0_0j9
  · exact n10711_0_0j10
private theorem n10712_0_0j0 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t0
private theorem n10712_0_0j1 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t1
private theorem n10712_0_0j2 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t2
private theorem n10712_0_0j3 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t3
private theorem n10712_0_0j5 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t5
private theorem n10712_0_0j6 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10712_0_0v (fun _ => activeSpan137) n10712_0_0t6
private theorem n10712_0_0j7 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t7
private theorem n10712_0_0j8 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t8
private theorem n10712_0_0j9 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10712_0_0v (by simp) n10712_0_0t9
private theorem n10712_0_0j4 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10712_valid endpointValue10713_valid endpointPass10712_4
private theorem n10712_0_0j10 : SpanFeatureComponent (atomOwner ⟨10712,by decide⟩) 137 (⟨487228537,707788800,by decide,by decide⟩ : ℚ) (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10712_valid endpointValue10713_valid endpointPass10712_10
theorem atomReplay10712 : Numerics.SpanFeatureBounds (atomOwner ⟨10712,by decide⟩) (atomSpan ⟨10712,by decide⟩) (atomLeft ⟨10712,by decide⟩) (atomRight ⟨10712,by decide⟩) := by
  have hs : atomSpan ⟨10712,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10712,by decide⟩ = (⟨487228537,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10712,by decide⟩ = (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10712_0_0j0
  · exact n10712_0_0j1
  · exact n10712_0_0j2
  · exact n10712_0_0j3
  · exact n10712_0_0j4
  · exact n10712_0_0j5
  · exact n10712_0_0j6
  · exact n10712_0_0j7
  · exact n10712_0_0j8
  · exact n10712_0_0j9
  · exact n10712_0_0j10
private theorem n10713_0_0j0 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t0
private theorem n10713_0_0j1 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t1
private theorem n10713_0_0j2 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t2
private theorem n10713_0_0j3 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t3
private theorem n10713_0_0j5 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t5
private theorem n10713_0_0j6 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10713_0_0v (fun _ => activeSpan137) n10713_0_0t6
private theorem n10713_0_0j7 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t7
private theorem n10713_0_0j8 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t8
private theorem n10713_0_0j9 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10713_0_0v (by simp) n10713_0_0t9
private theorem n10713_0_0j4 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10713_valid endpointValue10714_valid endpointPass10713_4
private theorem n10713_0_0j10 : SpanFeatureComponent (atomOwner ⟨10713,by decide⟩) 137 (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) (⟨35247,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10713_valid endpointValue10714_valid endpointPass10713_10
theorem atomReplay10713 : Numerics.SpanFeatureBounds (atomOwner ⟨10713,by decide⟩) (atomSpan ⟨10713,by decide⟩) (atomLeft ⟨10713,by decide⟩) (atomRight ⟨10713,by decide⟩) := by
  have hs : atomSpan ⟨10713,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10713,by decide⟩ = (⟨3897932401,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10713,by decide⟩ = (⟨35247,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10713_0_0j0
  · exact n10713_0_0j1
  · exact n10713_0_0j2
  · exact n10713_0_0j3
  · exact n10713_0_0j4
  · exact n10713_0_0j5
  · exact n10713_0_0j6
  · exact n10713_0_0j7
  · exact n10713_0_0j8
  · exact n10713_0_0j9
  · exact n10713_0_0j10
private theorem n10714_0_0j0 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t0
private theorem n10714_0_0j1 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t1
private theorem n10714_0_0j2 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t2
private theorem n10714_0_0j3 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t3
private theorem n10714_0_0j5 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t5
private theorem n10714_0_0j6 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10714_0_0v (fun _ => activeSpan137) n10714_0_0t6
private theorem n10714_0_0j7 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t7
private theorem n10714_0_0j8 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t8
private theorem n10714_0_0j9 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10714_0_0v (by simp) n10714_0_0t9
private theorem n10714_0_0j4 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10714_valid endpointValue10715_valid endpointPass10714_4
private theorem n10714_0_0j10 : SpanFeatureComponent (atomOwner ⟨10714,by decide⟩) 137 (⟨35247,51200,by decide,by decide⟩ : ℚ) (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10714_valid endpointValue10715_valid endpointPass10714_10
theorem atomReplay10714 : Numerics.SpanFeatureBounds (atomOwner ⟨10714,by decide⟩) (atomSpan ⟨10714,by decide⟩) (atomLeft ⟨10714,by decide⟩) (atomRight ⟨10714,by decide⟩) := by
  have hs : atomSpan ⟨10714,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10714,by decide⟩ = (⟨35247,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10714,by decide⟩ = (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10714_0_0j0
  · exact n10714_0_0j1
  · exact n10714_0_0j2
  · exact n10714_0_0j3
  · exact n10714_0_0j4
  · exact n10714_0_0j5
  · exact n10714_0_0j6
  · exact n10714_0_0j7
  · exact n10714_0_0j8
  · exact n10714_0_0j9
  · exact n10714_0_0j10
private theorem n10715_0_0j0 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t0
private theorem n10715_0_0j1 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t1
private theorem n10715_0_0j2 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t2
private theorem n10715_0_0j3 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t3
private theorem n10715_0_0j5 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t5
private theorem n10715_0_0j6 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10715_0_0v (fun _ => activeSpan137) n10715_0_0t6
private theorem n10715_0_0j7 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t7
private theorem n10715_0_0j8 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t8
private theorem n10715_0_0j9 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10715_0_0v (by simp) n10715_0_0t9
private theorem n10715_0_0j4 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10715_valid endpointValue10716_valid endpointPass10715_4
private theorem n10715_0_0j10 : SpanFeatureComponent (atomOwner ⟨10715,by decide⟩) 137 (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) (⟨19491215,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10715_valid endpointValue10716_valid endpointPass10715_10
theorem atomReplay10715 : Numerics.SpanFeatureBounds (atomOwner ⟨10715,by decide⟩) (atomSpan ⟨10715,by decide⟩) (atomLeft ⟨10715,by decide⟩) (atomRight ⟨10715,by decide⟩) := by
  have hs : atomSpan ⟨10715,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10715,by decide⟩ = (⟨3898139759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10715,by decide⟩ = (⟨19491215,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10715_0_0j0
  · exact n10715_0_0j1
  · exact n10715_0_0j2
  · exact n10715_0_0j3
  · exact n10715_0_0j4
  · exact n10715_0_0j5
  · exact n10715_0_0j6
  · exact n10715_0_0j7
  · exact n10715_0_0j8
  · exact n10715_0_0j9
  · exact n10715_0_0j10
private theorem n10716_0_0j0 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t0
private theorem n10716_0_0j1 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t1
private theorem n10716_0_0j2 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t2
private theorem n10716_0_0j3 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t3
private theorem n10716_0_0j5 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t5
private theorem n10716_0_0j6 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10716_0_0v (fun _ => activeSpan137) n10716_0_0t6
private theorem n10716_0_0j7 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t7
private theorem n10716_0_0j8 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t8
private theorem n10716_0_0j9 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10716_0_0v (by simp) n10716_0_0t9
private theorem n10716_0_0j4 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10716_valid endpointValue10717_valid endpointPass10716_4
private theorem n10716_0_0j10 : SpanFeatureComponent (atomOwner ⟨10716,by decide⟩) 137 (⟨19491215,28311552,by decide,by decide⟩ : ℚ) (⟨144383183,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10716_valid endpointValue10717_valid endpointPass10716_10
theorem atomReplay10716 : Numerics.SpanFeatureBounds (atomOwner ⟨10716,by decide⟩) (atomSpan ⟨10716,by decide⟩) (atomLeft ⟨10716,by decide⟩) (atomRight ⟨10716,by decide⟩) := by
  have hs : atomSpan ⟨10716,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10716,by decide⟩ = (⟨19491215,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10716,by decide⟩ = (⟨144383183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10716_0_0j0
  · exact n10716_0_0j1
  · exact n10716_0_0j2
  · exact n10716_0_0j3
  · exact n10716_0_0j4
  · exact n10716_0_0j5
  · exact n10716_0_0j6
  · exact n10716_0_0j7
  · exact n10716_0_0j8
  · exact n10716_0_0j9
  · exact n10716_0_0j10
private theorem n10717_0_0j0 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t0
private theorem n10717_0_0j1 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t1
private theorem n10717_0_0j2 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t2
private theorem n10717_0_0j3 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t3
private theorem n10717_0_0j5 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t5
private theorem n10717_0_0j6 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10717_0_0v (fun _ => activeSpan137) n10717_0_0t6
private theorem n10717_0_0j7 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t7
private theorem n10717_0_0j8 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t8
private theorem n10717_0_0j9 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10717_0_0v (by simp) n10717_0_0t9
private theorem n10717_0_0j4 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10717_valid endpointValue10718_valid endpointPass10717_4
private theorem n10717_0_0j10 : SpanFeatureComponent (atomOwner ⟨10717,by decide⟩) 137 (⟨144383183,209715200,by decide,by decide⟩ : ℚ) (⟨60913259,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10717_valid endpointValue10718_valid endpointPass10717_10
theorem atomReplay10717 : Numerics.SpanFeatureBounds (atomOwner ⟨10717,by decide⟩) (atomSpan ⟨10717,by decide⟩) (atomLeft ⟨10717,by decide⟩) (atomRight ⟨10717,by decide⟩) := by
  have hs : atomSpan ⟨10717,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10717,by decide⟩ = (⟨144383183,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10717,by decide⟩ = (⟨60913259,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10717_0_0j0
  · exact n10717_0_0j1
  · exact n10717_0_0j2
  · exact n10717_0_0j3
  · exact n10717_0_0j4
  · exact n10717_0_0j5
  · exact n10717_0_0j6
  · exact n10717_0_0j7
  · exact n10717_0_0j8
  · exact n10717_0_0j9
  · exact n10717_0_0j10
private theorem n10718_0_0j0 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t0
private theorem n10718_0_0j1 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t1
private theorem n10718_0_0j2 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t2
private theorem n10718_0_0j3 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t3
private theorem n10718_0_0j5 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t5
private theorem n10718_0_0j6 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10718_0_0v (fun _ => activeSpan137) n10718_0_0t6
private theorem n10718_0_0j7 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t7
private theorem n10718_0_0j8 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t8
private theorem n10718_0_0j9 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10718_0_0v (by simp) n10718_0_0t9
private theorem n10718_0_0j4 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10718_valid endpointValue10719_valid endpointPass10718_4
private theorem n10718_0_0j10 : SpanFeatureComponent (atomOwner ⟨10718,by decide⟩) 137 (⟨60913259,88473600,by decide,by decide⟩ : ℚ) (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10718_valid endpointValue10719_valid endpointPass10718_10
theorem atomReplay10718 : Numerics.SpanFeatureBounds (atomOwner ⟨10718,by decide⟩) (atomSpan ⟨10718,by decide⟩) (atomLeft ⟨10718,by decide⟩) (atomRight ⟨10718,by decide⟩) := by
  have hs : atomSpan ⟨10718,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10718,by decide⟩ = (⟨60913259,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10718,by decide⟩ = (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10718_0_0j0
  · exact n10718_0_0j1
  · exact n10718_0_0j2
  · exact n10718_0_0j3
  · exact n10718_0_0j4
  · exact n10718_0_0j5
  · exact n10718_0_0j6
  · exact n10718_0_0j7
  · exact n10718_0_0j8
  · exact n10718_0_0j9
  · exact n10718_0_0j10
private theorem n10719_0_0j0 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t0
private theorem n10719_0_0j1 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t1
private theorem n10719_0_0j2 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t2
private theorem n10719_0_0j3 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t3
private theorem n10719_0_0j5 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t5
private theorem n10719_0_0j6 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10719_0_0v (fun _ => activeSpan137) n10719_0_0t6
private theorem n10719_0_0j7 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t7
private theorem n10719_0_0j8 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t8
private theorem n10719_0_0j9 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10719_0_0v (by simp) n10719_0_0t9
private theorem n10719_0_0j4 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10719_valid endpointValue10720_valid endpointPass10719_4
private theorem n10719_0_0j10 : SpanFeatureComponent (atomOwner ⟨10719,by decide⟩) 137 (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) (⟨18049319,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10719_valid endpointValue10720_valid endpointPass10719_10
theorem atomReplay10719 : Numerics.SpanFeatureBounds (atomOwner ⟨10719,by decide⟩) (atomSpan ⟨10719,by decide⟩) (atomLeft ⟨10719,by decide⟩) (atomRight ⟨10719,by decide⟩) := by
  have hs : atomSpan ⟨10719,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10719,by decide⟩ = (⟨3898550899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10719,by decide⟩ = (⟨18049319,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10719_0_0j0
  · exact n10719_0_0j1
  · exact n10719_0_0j2
  · exact n10719_0_0j3
  · exact n10719_0_0j4
  · exact n10719_0_0j5
  · exact n10719_0_0j6
  · exact n10719_0_0j7
  · exact n10719_0_0j8
  · exact n10719_0_0j9
  · exact n10719_0_0j10

theorem replayPart334 : CoversIndices AtomReplayed 10688 10720 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10688 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10688
  · intro h
    exact atomReplay10689
  · intro h
    exact atomReplay10690
  · intro h
    exact atomReplay10691
  · intro h
    exact atomReplay10692
  · intro h
    exact atomReplay10693
  · intro h
    exact atomReplay10694
  · intro h
    exact atomReplay10695
  · intro h
    exact atomReplay10696
  · intro h
    exact atomReplay10697
  · intro h
    exact atomReplay10698
  · intro h
    exact atomReplay10699
  · intro h
    exact atomReplay10700
  · intro h
    exact atomReplay10701
  · intro h
    exact atomReplay10702
  · intro h
    exact atomReplay10703
  · intro h
    exact atomReplay10704
  · intro h
    exact atomReplay10705
  · intro h
    exact atomReplay10706
  · intro h
    exact atomReplay10707
  · intro h
    exact atomReplay10708
  · intro h
    exact atomReplay10709
  · intro h
    exact atomReplay10710
  · intro h
    exact atomReplay10711
  · intro h
    exact atomReplay10712
  · intro h
    exact atomReplay10713
  · intro h
    exact atomReplay10714
  · intro h
    exact atomReplay10715
  · intro h
    exact atomReplay10716
  · intro h
    exact atomReplay10717
  · intro h
    exact atomReplay10718
  · intro h
    exact atomReplay10719
end Frankl.CertificateFeature
