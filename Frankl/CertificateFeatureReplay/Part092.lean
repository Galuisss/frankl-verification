import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part092
import Frankl.CertificateFeatureReplay.Part090
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2944_0_0j0 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t0
private theorem n2944_0_0j1 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t1
private theorem n2944_0_0j2 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t2
private theorem n2944_0_0j3 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t3
private theorem n2944_0_0j5 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t5
private theorem n2944_0_0j6 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2944_0_0v (fun _ => activeSpan124) n2944_0_0t6
private theorem n2944_0_0j7 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t7
private theorem n2944_0_0j8 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t8
private theorem n2944_0_0j9 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2944_0_0v (by simp) n2944_0_0t9
private theorem n2944_0_0j4 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2944_valid endpointValue2945_valid endpointPass2944_4
private theorem n2944_0_0j10 : SpanFeatureComponent (atomOwner ⟨2944,by decide⟩) 124 (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) (⟨41925939,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2944_valid endpointValue2945_valid endpointPass2944_10
theorem atomReplay2944 : Numerics.SpanFeatureBounds (atomOwner ⟨2944,by decide⟩) (atomSpan ⟨2944,by decide⟩) (atomLeft ⟨2944,by decide⟩) (atomRight ⟨2944,by decide⟩) := by
  have hs : atomSpan ⟨2944,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2944,by decide⟩ = (⟨3537474893,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2944,by decide⟩ = (⟨41925939,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2944_0_0j0
  · exact n2944_0_0j1
  · exact n2944_0_0j2
  · exact n2944_0_0j3
  · exact n2944_0_0j4
  · exact n2944_0_0j5
  · exact n2944_0_0j6
  · exact n2944_0_0j7
  · exact n2944_0_0j8
  · exact n2944_0_0j9
  · exact n2944_0_0j10
private theorem n2945_0_0j0 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t0
private theorem n2945_0_0j1 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t1
private theorem n2945_0_0j2 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t2
private theorem n2945_0_0j3 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t3
private theorem n2945_0_0j5 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t5
private theorem n2945_0_0j6 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2945_0_0v (fun _ => activeSpan124) n2945_0_0t6
private theorem n2945_0_0j7 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t7
private theorem n2945_0_0j8 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t8
private theorem n2945_0_0j9 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2945_0_0v (by simp) n2945_0_0t9
private theorem n2945_0_0j4 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2945_valid endpointValue2946_valid endpointPass2945_4
private theorem n2945_0_0j10 : SpanFeatureComponent (atomOwner ⟨2945,by decide⟩) 124 (⟨41925939,67108864,by decide,by decide⟩ : ℚ) (⟨55273861,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2945_valid endpointValue2946_valid endpointPass2945_10
theorem atomReplay2945 : Numerics.SpanFeatureBounds (atomOwner ⟨2945,by decide⟩) (atomSpan ⟨2945,by decide⟩) (atomLeft ⟨2945,by decide⟩) (atomRight ⟨2945,by decide⟩) := by
  have hs : atomSpan ⟨2945,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2945,by decide⟩ = (⟨41925939,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2945,by decide⟩ = (⟨55273861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2945_0_0j0
  · exact n2945_0_0j1
  · exact n2945_0_0j2
  · exact n2945_0_0j3
  · exact n2945_0_0j4
  · exact n2945_0_0j5
  · exact n2945_0_0j6
  · exact n2945_0_0j7
  · exact n2945_0_0j8
  · exact n2945_0_0j9
  · exact n2945_0_0j10
private theorem n2946_0_0j0 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t0
private theorem n2946_0_0j1 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t1
private theorem n2946_0_0j2 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t2
private theorem n2946_0_0j3 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t3
private theorem n2946_0_0j5 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t5
private theorem n2946_0_0j6 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2946_0_0v (fun _ => activeSpan124) n2946_0_0t6
private theorem n2946_0_0j7 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t7
private theorem n2946_0_0j8 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t8
private theorem n2946_0_0j9 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2946_0_0v (by simp) n2946_0_0t9
private theorem n2946_0_0j4 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2946_valid endpointValue2947_valid endpointPass2946_4
private theorem n2946_0_0j10 : SpanFeatureComponent (atomOwner ⟨2946,by decide⟩) 124 (⟨55273861,88473600,by decide,by decide⟩ : ℚ) (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2946_valid endpointValue2947_valid endpointPass2946_10
theorem atomReplay2946 : Numerics.SpanFeatureBounds (atomOwner ⟨2946,by decide⟩) (atomSpan ⟨2946,by decide⟩) (atomLeft ⟨2946,by decide⟩) (atomRight ⟨2946,by decide⟩) := by
  have hs : atomSpan ⟨2946,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2946,by decide⟩ = (⟨55273861,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2946,by decide⟩ = (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2946_0_0j0
  · exact n2946_0_0j1
  · exact n2946_0_0j2
  · exact n2946_0_0j3
  · exact n2946_0_0j4
  · exact n2946_0_0j5
  · exact n2946_0_0j6
  · exact n2946_0_0j7
  · exact n2946_0_0j8
  · exact n2946_0_0j9
  · exact n2946_0_0j10
private theorem n2947_0_0j0 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t0
private theorem n2947_0_0j1 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t1
private theorem n2947_0_0j2 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t2
private theorem n2947_0_0j3 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t3
private theorem n2947_0_0j5 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t5
private theorem n2947_0_0j6 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2947_0_0v (fun _ => activeSpan124) n2947_0_0t6
private theorem n2947_0_0j7 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t7
private theorem n2947_0_0j8 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t8
private theorem n2947_0_0j9 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2947_0_0v (by simp) n2947_0_0t9
private theorem n2947_0_0j4 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2947_valid endpointValue2948_valid endpointPass2947_4
private theorem n2947_0_0j10 : SpanFeatureComponent (atomOwner ⟨2947,by decide⟩) 124 (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) (⟨5240857,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2947_valid endpointValue2948_valid endpointPass2947_10
theorem atomReplay2947 : Numerics.SpanFeatureBounds (atomOwner ⟨2947,by decide⟩) (atomSpan ⟨2947,by decide⟩) (atomLeft ⟨2947,by decide⟩) (atomRight ⟨2947,by decide⟩) := by
  have hs : atomSpan ⟨2947,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2947,by decide⟩ = (⟨28300423159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2947,by decide⟩ = (⟨5240857,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2947_0_0j0
  · exact n2947_0_0j1
  · exact n2947_0_0j2
  · exact n2947_0_0j3
  · exact n2947_0_0j4
  · exact n2947_0_0j5
  · exact n2947_0_0j6
  · exact n2947_0_0j7
  · exact n2947_0_0j8
  · exact n2947_0_0j9
  · exact n2947_0_0j10
private theorem n2948_0_0j0 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t0
private theorem n2948_0_0j1 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t1
private theorem n2948_0_0j2 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t2
private theorem n2948_0_0j3 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t3
private theorem n2948_0_0j5 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t5
private theorem n2948_0_0j6 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2948_0_0v (fun _ => activeSpan124) n2948_0_0t6
private theorem n2948_0_0j7 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t7
private theorem n2948_0_0j8 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t8
private theorem n2948_0_0j9 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2948_0_0v (by simp) n2948_0_0t9
private theorem n2948_0_0j4 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2948_valid endpointValue2949_valid endpointPass2948_4
private theorem n2948_0_0j10 : SpanFeatureComponent (atomOwner ⟨2948,by decide⟩) 124 (⟨5240857,8388608,by decide,by decide⟩ : ℚ) (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2948_valid endpointValue2949_valid endpointPass2948_10
theorem atomReplay2948 : Numerics.SpanFeatureBounds (atomOwner ⟨2948,by decide⟩) (atomSpan ⟨2948,by decide⟩) (atomLeft ⟨2948,by decide⟩) (atomRight ⟨2948,by decide⟩) := by
  have hs : atomSpan ⟨2948,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2948,by decide⟩ = (⟨5240857,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2948,by decide⟩ = (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2948_0_0j0
  · exact n2948_0_0j1
  · exact n2948_0_0j2
  · exact n2948_0_0j3
  · exact n2948_0_0j4
  · exact n2948_0_0j5
  · exact n2948_0_0j6
  · exact n2948_0_0j7
  · exact n2948_0_0j8
  · exact n2948_0_0j9
  · exact n2948_0_0j10
private theorem n2949_0_0j0 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t0
private theorem n2949_0_0j1 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t1
private theorem n2949_0_0j2 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t2
private theorem n2949_0_0j3 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t3
private theorem n2949_0_0j5 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t5
private theorem n2949_0_0j6 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2949_0_0v (fun _ => activeSpan124) n2949_0_0t6
private theorem n2949_0_0j7 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t7
private theorem n2949_0_0j8 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t8
private theorem n2949_0_0j9 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2949_0_0v (by simp) n2949_0_0t9
private theorem n2949_0_0j4 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2949_valid endpointValue2950_valid endpointPass2949_4
private theorem n2949_0_0j10 : SpanFeatureComponent (atomOwner ⟨2949,by decide⟩) 124 (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) (⟨17688145,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2949_valid endpointValue2950_valid endpointPass2949_10
theorem atomReplay2949 : Numerics.SpanFeatureBounds (atomOwner ⟨2949,by decide⟩) (atomSpan ⟨2949,by decide⟩) (atomLeft ⟨2949,by decide⟩) (atomRight ⟨2949,by decide⟩) := by
  have hs : atomSpan ⟨2949,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2949,by decide⟩ = (⟨28300830749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2949,by decide⟩ = (⟨17688145,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2949_0_0j0
  · exact n2949_0_0j1
  · exact n2949_0_0j2
  · exact n2949_0_0j3
  · exact n2949_0_0j4
  · exact n2949_0_0j5
  · exact n2949_0_0j6
  · exact n2949_0_0j7
  · exact n2949_0_0j8
  · exact n2949_0_0j9
  · exact n2949_0_0j10
private theorem n2950_0_0j0 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t0
private theorem n2950_0_0j1 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t1
private theorem n2950_0_0j2 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t2
private theorem n2950_0_0j3 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t3
private theorem n2950_0_0j5 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t5
private theorem n2950_0_0j6 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2950_0_0v (fun _ => activeSpan124) n2950_0_0t6
private theorem n2950_0_0j7 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t7
private theorem n2950_0_0j8 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t8
private theorem n2950_0_0j9 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2950_0_0v (by simp) n2950_0_0t9
private theorem n2950_0_0j4 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2950_valid endpointValue2951_valid endpointPass2950_4
private theorem n2950_0_0j10 : SpanFeatureComponent (atomOwner ⟨2950,by decide⟩) 124 (⟨17688145,28311552,by decide,by decide⟩ : ℚ) (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2950_valid endpointValue2951_valid endpointPass2950_10
theorem atomReplay2950 : Numerics.SpanFeatureBounds (atomOwner ⟨2950,by decide⟩) (atomSpan ⟨2950,by decide⟩) (atomLeft ⟨2950,by decide⟩) (atomRight ⟨2950,by decide⟩) := by
  have hs : atomSpan ⟨2950,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2950,by decide⟩ = (⟨17688145,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2950,by decide⟩ = (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2950_0_0j0
  · exact n2950_0_0j1
  · exact n2950_0_0j2
  · exact n2950_0_0j3
  · exact n2950_0_0j4
  · exact n2950_0_0j5
  · exact n2950_0_0j6
  · exact n2950_0_0j7
  · exact n2950_0_0j8
  · exact n2950_0_0j9
  · exact n2950_0_0j10
private theorem n2951_0_0j0 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t0
private theorem n2951_0_0j1 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t1
private theorem n2951_0_0j2 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t2
private theorem n2951_0_0j3 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t3
private theorem n2951_0_0j5 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t5
private theorem n2951_0_0j6 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2951_0_0v (fun _ => activeSpan124) n2951_0_0t6
private theorem n2951_0_0j7 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t7
private theorem n2951_0_0j8 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t8
private theorem n2951_0_0j9 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2951_0_0v (by simp) n2951_0_0t9
private theorem n2951_0_0j4 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2951_valid endpointValue2952_valid endpointPass2951_4
private theorem n2951_0_0j10 : SpanFeatureComponent (atomOwner ⟨2951,by decide⟩) 124 (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2951_valid endpointValue2952_valid endpointPass2951_10
theorem atomReplay2951 : Numerics.SpanFeatureBounds (atomOwner ⟨2951,by decide⟩) (atomSpan ⟨2951,by decide⟩) (atomLeft ⟨2951,by decide⟩) (atomRight ⟨2951,by decide⟩) := by
  have hs : atomSpan ⟨2951,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2951,by decide⟩ = (⟨1048193761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2951,by decide⟩ = (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2951_0_0j0
  · exact n2951_0_0j1
  · exact n2951_0_0j2
  · exact n2951_0_0j3
  · exact n2951_0_0j4
  · exact n2951_0_0j5
  · exact n2951_0_0j6
  · exact n2951_0_0j7
  · exact n2951_0_0j8
  · exact n2951_0_0j9
  · exact n2951_0_0j10
private theorem n2952_0_0j0 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t0
private theorem n2952_0_0j1 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t1
private theorem n2952_0_0j2 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t2
private theorem n2952_0_0j3 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t3
private theorem n2952_0_0j5 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t5
private theorem n2952_0_0j6 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2952_0_0v (fun _ => activeSpan124) n2952_0_0t6
private theorem n2952_0_0j7 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t7
private theorem n2952_0_0j8 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t8
private theorem n2952_0_0j9 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2952_0_0v (by simp) n2952_0_0t9
private theorem n2952_0_0j4 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2952_valid endpointValue2953_valid endpointPass2952_4
private theorem n2952_0_0j10 : SpanFeatureComponent (atomOwner ⟨2952,by decide⟩) 124 (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2952_valid endpointValue2953_valid endpointPass2952_10
theorem atomReplay2952 : Numerics.SpanFeatureBounds (atomOwner ⟨2952,by decide⟩) (atomSpan ⟨2952,by decide⟩) (atomLeft ⟨2952,by decide⟩) (atomRight ⟨2952,by decide⟩) := by
  have hs : atomSpan ⟨2952,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2952,by decide⟩ = (⟨3537678673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2952,by decide⟩ = (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2952_0_0j0
  · exact n2952_0_0j1
  · exact n2952_0_0j2
  · exact n2952_0_0j3
  · exact n2952_0_0j4
  · exact n2952_0_0j5
  · exact n2952_0_0j6
  · exact n2952_0_0j7
  · exact n2952_0_0j8
  · exact n2952_0_0j9
  · exact n2952_0_0j10
private theorem n2953_0_0j0 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t0
private theorem n2953_0_0j1 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t1
private theorem n2953_0_0j2 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t2
private theorem n2953_0_0j3 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t3
private theorem n2953_0_0j5 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t5
private theorem n2953_0_0j6 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2953_0_0v (fun _ => activeSpan124) n2953_0_0t6
private theorem n2953_0_0j7 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t7
private theorem n2953_0_0j8 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t8
private theorem n2953_0_0j9 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2953_0_0v (by simp) n2953_0_0t9
private theorem n2953_0_0j4 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2953_valid endpointValue2954_valid endpointPass2953_4
private theorem n2953_0_0j10 : SpanFeatureComponent (atomOwner ⟨2953,by decide⟩) 124 (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) (⟨31989,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2953_valid endpointValue2954_valid endpointPass2953_10
theorem atomReplay2953 : Numerics.SpanFeatureBounds (atomOwner ⟨2953,by decide⟩) (atomSpan ⟨2953,by decide⟩) (atomLeft ⟨2953,by decide⟩) (atomRight ⟨2953,by decide⟩) := by
  have hs : atomSpan ⟨2953,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2953,by decide⟩ = (⟨5660325101,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2953,by decide⟩ = (⟨31989,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2953_0_0j0
  · exact n2953_0_0j1
  · exact n2953_0_0j2
  · exact n2953_0_0j3
  · exact n2953_0_0j4
  · exact n2953_0_0j5
  · exact n2953_0_0j6
  · exact n2953_0_0j7
  · exact n2953_0_0j8
  · exact n2953_0_0j9
  · exact n2953_0_0j10
private theorem n2954_0_0j0 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t0
private theorem n2954_0_0j1 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t1
private theorem n2954_0_0j2 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t2
private theorem n2954_0_0j3 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t3
private theorem n2954_0_0j5 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t5
private theorem n2954_0_0j6 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2954_0_0v (fun _ => activeSpan124) n2954_0_0t6
private theorem n2954_0_0j7 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t7
private theorem n2954_0_0j8 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t8
private theorem n2954_0_0j9 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2954_0_0v (by simp) n2954_0_0t9
private theorem n2954_0_0j4 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2954_valid endpointValue2955_valid endpointPass2954_4
private theorem n2954_0_0j10 : SpanFeatureComponent (atomOwner ⟨2954,by decide⟩) 124 (⟨31989,51200,by decide,by decide⟩ : ℚ) (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2954_valid endpointValue2955_valid endpointPass2954_10
theorem atomReplay2954 : Numerics.SpanFeatureBounds (atomOwner ⟨2954,by decide⟩) (atomSpan ⟨2954,by decide⟩) (atomLeft ⟨2954,by decide⟩) (atomRight ⟨2954,by decide⟩) := by
  have hs : atomSpan ⟨2954,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2954,by decide⟩ = (⟨31989,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2954,by decide⟩ = (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2954_0_0j0
  · exact n2954_0_0j1
  · exact n2954_0_0j2
  · exact n2954_0_0j3
  · exact n2954_0_0j4
  · exact n2954_0_0j5
  · exact n2954_0_0j6
  · exact n2954_0_0j7
  · exact n2954_0_0j8
  · exact n2954_0_0j9
  · exact n2954_0_0j10
private theorem n2955_0_0j0 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t0
private theorem n2955_0_0j1 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t1
private theorem n2955_0_0j2 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t2
private theorem n2955_0_0j3 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t3
private theorem n2955_0_0j5 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t5
private theorem n2955_0_0j6 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2955_0_0v (fun _ => activeSpan124) n2955_0_0t6
private theorem n2955_0_0j7 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t7
private theorem n2955_0_0j8 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t8
private theorem n2955_0_0j9 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2955_0_0v (by simp) n2955_0_0t9
private theorem n2955_0_0j4 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2955_valid endpointValue2956_valid endpointPass2955_4
private theorem n2955_0_0j10 : SpanFeatureComponent (atomOwner ⟨2955,by decide⟩) 124 (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2955_valid endpointValue2956_valid endpointPass2955_10
theorem atomReplay2955 : Numerics.SpanFeatureBounds (atomOwner ⟨2955,by decide⟩) (atomSpan ⟨2955,by decide⟩) (atomLeft ⟨2955,by decide⟩) (atomRight ⟨2955,by decide⟩) := by
  have hs : atomSpan ⟨2955,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2955,by decide⟩ = (⟨1132080503,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2955,by decide⟩ = (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2955_0_0j0
  · exact n2955_0_0j1
  · exact n2955_0_0j2
  · exact n2955_0_0j3
  · exact n2955_0_0j4
  · exact n2955_0_0j5
  · exact n2955_0_0j6
  · exact n2955_0_0j7
  · exact n2955_0_0j8
  · exact n2955_0_0j9
  · exact n2955_0_0j10
private theorem n2956_0_0j0 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t0
private theorem n2956_0_0j1 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t1
private theorem n2956_0_0j2 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t2
private theorem n2956_0_0j3 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t3
private theorem n2956_0_0j5 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t5
private theorem n2956_0_0j6 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2956_0_0v (fun _ => activeSpan124) n2956_0_0t6
private theorem n2956_0_0j7 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t7
private theorem n2956_0_0j8 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t8
private theorem n2956_0_0j9 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2956_0_0v (by simp) n2956_0_0t9
private theorem n2956_0_0j4 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2956_valid endpointValue2957_valid endpointPass2956_4
private theorem n2956_0_0j10 : SpanFeatureComponent (atomOwner ⟨2956,by decide⟩) 124 (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2956_valid endpointValue2957_valid endpointPass2956_10
theorem atomReplay2956 : Numerics.SpanFeatureBounds (atomOwner ⟨2956,by decide⟩) (atomSpan ⟨2956,by decide⟩) (atomLeft ⟨2956,by decide⟩) (atomRight ⟨2956,by decide⟩) := by
  have hs : atomSpan ⟨2956,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2956,by decide⟩ = (⟨3537775439,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2956,by decide⟩ = (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2956_0_0j0
  · exact n2956_0_0j1
  · exact n2956_0_0j2
  · exact n2956_0_0j3
  · exact n2956_0_0j4
  · exact n2956_0_0j5
  · exact n2956_0_0j6
  · exact n2956_0_0j7
  · exact n2956_0_0j8
  · exact n2956_0_0j9
  · exact n2956_0_0j10
private theorem n2957_0_0j0 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t0
private theorem n2957_0_0j1 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t1
private theorem n2957_0_0j2 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t2
private theorem n2957_0_0j3 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t3
private theorem n2957_0_0j5 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t5
private theorem n2957_0_0j6 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2957_0_0v (fun _ => activeSpan124) n2957_0_0t6
private theorem n2957_0_0j7 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t7
private theorem n2957_0_0j8 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t8
private theorem n2957_0_0j9 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2957_0_0v (by simp) n2957_0_0t9
private theorem n2957_0_0j4 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2957_valid endpointValue2958_valid endpointPass2957_4
private theorem n2957_0_0j10 : SpanFeatureComponent (atomOwner ⟨2957,by decide⟩) 124 (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) (⟨88445563,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2957_valid endpointValue2958_valid endpointPass2957_10
theorem atomReplay2957 : Numerics.SpanFeatureBounds (atomOwner ⟨2957,by decide⟩) (atomSpan ⟨2957,by decide⟩) (atomLeft ⟨2957,by decide⟩) (atomRight ⟨2957,by decide⟩) := by
  have hs : atomSpan ⟨2957,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2957,by decide⟩ = (⟨1048236767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2957,by decide⟩ = (⟨88445563,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2957_0_0j0
  · exact n2957_0_0j1
  · exact n2957_0_0j2
  · exact n2957_0_0j3
  · exact n2957_0_0j4
  · exact n2957_0_0j5
  · exact n2957_0_0j6
  · exact n2957_0_0j7
  · exact n2957_0_0j8
  · exact n2957_0_0j9
  · exact n2957_0_0j10
private theorem n2958_0_0j0 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t0
private theorem n2958_0_0j1 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t1
private theorem n2958_0_0j2 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t2
private theorem n2958_0_0j3 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t3
private theorem n2958_0_0j5 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t5
private theorem n2958_0_0j6 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2958_0_0v (fun _ => activeSpan124) n2958_0_0t6
private theorem n2958_0_0j7 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t7
private theorem n2958_0_0j8 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t8
private theorem n2958_0_0j9 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2958_0_0v (by simp) n2958_0_0t9
private theorem n2958_0_0j4 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2958_valid endpointValue2959_valid endpointPass2958_4
private theorem n2958_0_0j10 : SpanFeatureComponent (atomOwner ⟨2958,by decide⟩) 124 (⟨88445563,141557760,by decide,by decide⟩ : ℚ) (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2958_valid endpointValue2959_valid endpointPass2958_10
theorem atomReplay2958 : Numerics.SpanFeatureBounds (atomOwner ⟨2958,by decide⟩) (atomSpan ⟨2958,by decide⟩) (atomLeft ⟨2958,by decide⟩) (atomRight ⟨2958,by decide⟩) := by
  have hs : atomSpan ⟨2958,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2958,by decide⟩ = (⟨88445563,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2958,by decide⟩ = (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2958_0_0j0
  · exact n2958_0_0j1
  · exact n2958_0_0j2
  · exact n2958_0_0j3
  · exact n2958_0_0j4
  · exact n2958_0_0j5
  · exact n2958_0_0j6
  · exact n2958_0_0j7
  · exact n2958_0_0j8
  · exact n2958_0_0j9
  · exact n2958_0_0j10
private theorem n2959_0_0j0 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t0
private theorem n2959_0_0j1 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t1
private theorem n2959_0_0j2 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t2
private theorem n2959_0_0j3 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t3
private theorem n2959_0_0j5 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t5
private theorem n2959_0_0j6 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2959_0_0v (fun _ => activeSpan124) n2959_0_0t6
private theorem n2959_0_0j7 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t7
private theorem n2959_0_0j8 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t8
private theorem n2959_0_0j9 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2959_0_0v (by simp) n2959_0_0t9
private theorem n2959_0_0j4 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2959_valid endpointValue2960_valid endpointPass2959_4
private theorem n2959_0_0j10 : SpanFeatureComponent (atomOwner ⟨2959,by decide⟩) 124 (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) (⟨5241287,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2959_valid endpointValue2960_valid endpointPass2959_10
theorem atomReplay2959 : Numerics.SpanFeatureBounds (atomOwner ⟨2959,by decide⟩) (atomSpan ⟨2959,by decide⟩) (atomLeft ⟨2959,by decide⟩) (atomRight ⟨2959,by decide⟩) := by
  have hs : atomSpan ⟨2959,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2959,by decide⟩ = (⟨28302765859,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2959,by decide⟩ = (⟨5241287,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2959_0_0j0
  · exact n2959_0_0j1
  · exact n2959_0_0j2
  · exact n2959_0_0j3
  · exact n2959_0_0j4
  · exact n2959_0_0j5
  · exact n2959_0_0j6
  · exact n2959_0_0j7
  · exact n2959_0_0j8
  · exact n2959_0_0j9
  · exact n2959_0_0j10
private theorem n2960_0_0j0 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t0
private theorem n2960_0_0j1 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t1
private theorem n2960_0_0j2 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t2
private theorem n2960_0_0j3 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t3
private theorem n2960_0_0j5 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t5
private theorem n2960_0_0j6 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2960_0_0v (fun _ => activeSpan124) n2960_0_0t6
private theorem n2960_0_0j7 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t7
private theorem n2960_0_0j8 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t8
private theorem n2960_0_0j9 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2960_0_0v (by simp) n2960_0_0t9
private theorem n2960_0_0j4 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2960_valid endpointValue2961_valid endpointPass2960_4
private theorem n2960_0_0j10 : SpanFeatureComponent (atomOwner ⟨2960,by decide⟩) 124 (⟨5241287,8388608,by decide,by decide⟩ : ℚ) (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2960_valid endpointValue2961_valid endpointPass2960_10
theorem atomReplay2960 : Numerics.SpanFeatureBounds (atomOwner ⟨2960,by decide⟩) (atomSpan ⟨2960,by decide⟩) (atomLeft ⟨2960,by decide⟩) (atomRight ⟨2960,by decide⟩) := by
  have hs : atomSpan ⟨2960,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2960,by decide⟩ = (⟨5241287,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2960,by decide⟩ = (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2960_0_0j0
  · exact n2960_0_0j1
  · exact n2960_0_0j2
  · exact n2960_0_0j3
  · exact n2960_0_0j4
  · exact n2960_0_0j5
  · exact n2960_0_0j6
  · exact n2960_0_0j7
  · exact n2960_0_0j8
  · exact n2960_0_0j9
  · exact n2960_0_0j10
private theorem n2961_0_0j0 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t0
private theorem n2961_0_0j1 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t1
private theorem n2961_0_0j2 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t2
private theorem n2961_0_0j3 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t3
private theorem n2961_0_0j5 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t5
private theorem n2961_0_0j6 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2961_0_0v (fun _ => activeSpan124) n2961_0_0t6
private theorem n2961_0_0j7 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t7
private theorem n2961_0_0j8 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t8
private theorem n2961_0_0j9 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2961_0_0v (by simp) n2961_0_0t9
private theorem n2961_0_0j4 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2961_valid endpointValue2962_valid endpointPass2961_4
private theorem n2961_0_0j10 : SpanFeatureComponent (atomOwner ⟨2961,by decide⟩) 124 (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) (⟨55279907,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2961_valid endpointValue2962_valid endpointPass2961_10
theorem atomReplay2961 : Numerics.SpanFeatureBounds (atomOwner ⟨2961,by decide⟩) (atomSpan ⟨2961,by decide⟩) (atomLeft ⟨2961,by decide⟩) (atomRight ⟨2961,by decide⟩) := by
  have hs : atomSpan ⟨2961,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2961,by decide⟩ = (⟨28303131977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2961,by decide⟩ = (⟨55279907,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2961_0_0j0
  · exact n2961_0_0j1
  · exact n2961_0_0j2
  · exact n2961_0_0j3
  · exact n2961_0_0j4
  · exact n2961_0_0j5
  · exact n2961_0_0j6
  · exact n2961_0_0j7
  · exact n2961_0_0j8
  · exact n2961_0_0j9
  · exact n2961_0_0j10
private theorem n2962_0_0j0 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t0
private theorem n2962_0_0j1 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t1
private theorem n2962_0_0j2 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t2
private theorem n2962_0_0j3 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t3
private theorem n2962_0_0j5 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t5
private theorem n2962_0_0j6 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2962_0_0v (fun _ => activeSpan124) n2962_0_0t6
private theorem n2962_0_0j7 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t7
private theorem n2962_0_0j8 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t8
private theorem n2962_0_0j9 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2962_0_0v (by simp) n2962_0_0t9
private theorem n2962_0_0j4 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2962_valid endpointValue2963_valid endpointPass2962_4
private theorem n2962_0_0j10 : SpanFeatureComponent (atomOwner ⟨2962,by decide⟩) 124 (⟨55279907,88473600,by decide,by decide⟩ : ℚ) (⟨209655489,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2962_valid endpointValue2963_valid endpointPass2962_10
theorem atomReplay2962 : Numerics.SpanFeatureBounds (atomOwner ⟨2962,by decide⟩) (atomSpan ⟨2962,by decide⟩) (atomLeft ⟨2962,by decide⟩) (atomRight ⟨2962,by decide⟩) := by
  have hs : atomSpan ⟨2962,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2962,by decide⟩ = (⟨55279907,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2962,by decide⟩ = (⟨209655489,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2962_0_0j0
  · exact n2962_0_0j1
  · exact n2962_0_0j2
  · exact n2962_0_0j3
  · exact n2962_0_0j4
  · exact n2962_0_0j5
  · exact n2962_0_0j6
  · exact n2962_0_0j7
  · exact n2962_0_0j8
  · exact n2962_0_0j9
  · exact n2962_0_0j10
private theorem n2963_0_0j0 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t0
private theorem n2963_0_0j1 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t1
private theorem n2963_0_0j2 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t2
private theorem n2963_0_0j3 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t3
private theorem n2963_0_0j5 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t5
private theorem n2963_0_0j6 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2963_0_0v (fun _ => activeSpan124) n2963_0_0t6
private theorem n2963_0_0j7 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t7
private theorem n2963_0_0j8 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t8
private theorem n2963_0_0j9 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2963_0_0v (by simp) n2963_0_0t9
private theorem n2963_0_0j4 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2963_valid endpointValue2964_valid endpointPass2963_4
private theorem n2963_0_0j10 : SpanFeatureComponent (atomOwner ⟨2963,by decide⟩) 124 (⟨209655489,335544320,by decide,by decide⟩ : ℚ) (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2963_valid endpointValue2964_valid endpointPass2963_10
theorem atomReplay2963 : Numerics.SpanFeatureBounds (atomOwner ⟨2963,by decide⟩) (atomSpan ⟨2963,by decide⟩) (atomLeft ⟨2963,by decide⟩) (atomRight ⟨2963,by decide⟩) := by
  have hs : atomSpan ⟨2963,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2963,by decide⟩ = (⟨209655489,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2963,by decide⟩ = (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2963_0_0j0
  · exact n2963_0_0j1
  · exact n2963_0_0j2
  · exact n2963_0_0j3
  · exact n2963_0_0j4
  · exact n2963_0_0j5
  · exact n2963_0_0j6
  · exact n2963_0_0j7
  · exact n2963_0_0j8
  · exact n2963_0_0j9
  · exact n2963_0_0j10
private theorem n2964_0_0j0 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t0
private theorem n2964_0_0j1 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t1
private theorem n2964_0_0j2 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t2
private theorem n2964_0_0j3 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t3
private theorem n2964_0_0j5 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t5
private theorem n2964_0_0j6 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2964_0_0v (fun _ => activeSpan124) n2964_0_0t6
private theorem n2964_0_0j7 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t7
private theorem n2964_0_0j8 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t8
private theorem n2964_0_0j9 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2964_0_0v (by simp) n2964_0_0t9
private theorem n2964_0_0j4 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2964_valid endpointValue2965_valid endpointPass2964_4
private theorem n2964_0_0j10 : SpanFeatureComponent (atomOwner ⟨2964,by decide⟩) 124 (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2964_valid endpointValue2965_valid endpointPass2964_10
theorem atomReplay2964 : Numerics.SpanFeatureBounds (atomOwner ⟨2964,by decide⟩) (atomSpan ⟨2964,by decide⟩) (atomLeft ⟨2964,by decide⟩) (atomRight ⟨2964,by decide⟩) := by
  have hs : atomSpan ⟨2964,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2964,by decide⟩ = (⟨3537958483,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2964,by decide⟩ = (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2964_0_0j0
  · exact n2964_0_0j1
  · exact n2964_0_0j2
  · exact n2964_0_0j3
  · exact n2964_0_0j4
  · exact n2964_0_0j5
  · exact n2964_0_0j6
  · exact n2964_0_0j7
  · exact n2964_0_0j8
  · exact n2964_0_0j9
  · exact n2964_0_0j10
private theorem n2965_0_0j0 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t0
private theorem n2965_0_0j1 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t1
private theorem n2965_0_0j2 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t2
private theorem n2965_0_0j3 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t3
private theorem n2965_0_0j5 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t5
private theorem n2965_0_0j6 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2965_0_0v (fun _ => activeSpan124) n2965_0_0t6
private theorem n2965_0_0j7 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t7
private theorem n2965_0_0j8 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t8
private theorem n2965_0_0j9 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2965_0_0v (by simp) n2965_0_0t9
private theorem n2965_0_0j4 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2965_valid endpointValue2966_valid endpointPass2965_4
private theorem n2965_0_0j10 : SpanFeatureComponent (atomOwner ⟨2965,by decide⟩) 124 (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) (⟨16379639,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2965_valid endpointValue2966_valid endpointPass2965_10
theorem atomReplay2965 : Numerics.SpanFeatureBounds (atomOwner ⟨2965,by decide⟩) (atomSpan ⟨2965,by decide⟩) (atomLeft ⟨2965,by decide⟩) (atomRight ⟨2965,by decide⟩) := by
  have hs : atomSpan ⟨2965,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2965,by decide⟩ = (⟨1132153717,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2965,by decide⟩ = (⟨16379639,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2965_0_0j0
  · exact n2965_0_0j1
  · exact n2965_0_0j2
  · exact n2965_0_0j3
  · exact n2965_0_0j4
  · exact n2965_0_0j5
  · exact n2965_0_0j6
  · exact n2965_0_0j7
  · exact n2965_0_0j8
  · exact n2965_0_0j9
  · exact n2965_0_0j10
private theorem n2966_0_0j0 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t0
private theorem n2966_0_0j1 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t1
private theorem n2966_0_0j2 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t2
private theorem n2966_0_0j3 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t3
private theorem n2966_0_0j5 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t5
private theorem n2966_0_0j6 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2966_0_0v (fun _ => activeSpan124) n2966_0_0t6
private theorem n2966_0_0j7 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t7
private theorem n2966_0_0j8 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t8
private theorem n2966_0_0j9 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2966_0_0v (by simp) n2966_0_0t9
private theorem n2966_0_0j4 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2966_valid endpointValue2967_valid endpointPass2966_4
private theorem n2966_0_0j10 : SpanFeatureComponent (atomOwner ⟨2966,by decide⟩) 124 (⟨16379639,26214400,by decide,by decide⟩ : ℚ) (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2966_valid endpointValue2967_valid endpointPass2966_10
theorem atomReplay2966 : Numerics.SpanFeatureBounds (atomOwner ⟨2966,by decide⟩) (atomSpan ⟨2966,by decide⟩) (atomLeft ⟨2966,by decide⟩) (atomRight ⟨2966,by decide⟩) := by
  have hs : atomSpan ⟨2966,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2966,by decide⟩ = (⟨16379639,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2966,by decide⟩ = (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2966_0_0j0
  · exact n2966_0_0j1
  · exact n2966_0_0j2
  · exact n2966_0_0j3
  · exact n2966_0_0j4
  · exact n2966_0_0j5
  · exact n2966_0_0j6
  · exact n2966_0_0j7
  · exact n2966_0_0j8
  · exact n2966_0_0j9
  · exact n2966_0_0j10
private theorem n2967_0_0j0 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t0
private theorem n2967_0_0j1 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t1
private theorem n2967_0_0j2 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t2
private theorem n2967_0_0j3 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t3
private theorem n2967_0_0j5 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t5
private theorem n2967_0_0j6 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2967_0_0v (fun _ => activeSpan124) n2967_0_0t6
private theorem n2967_0_0j7 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t7
private theorem n2967_0_0j8 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t8
private theorem n2967_0_0j9 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2967_0_0v (by simp) n2967_0_0t9
private theorem n2967_0_0j4 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2967_valid endpointValue2968_valid endpointPass2967_4
private theorem n2967_0_0j10 : SpanFeatureComponent (atomOwner ⟨2967,by decide⟩) 124 (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2967_valid endpointValue2968_valid endpointPass2967_10
theorem atomReplay2967 : Numerics.SpanFeatureBounds (atomOwner ⟨2967,by decide⟩) (atomSpan ⟨2967,by decide⟩) (atomLeft ⟨2967,by decide⟩) (atomRight ⟨2967,by decide⟩) := by
  have hs : atomSpan ⟨2967,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2967,by decide⟩ = (⟨28304187659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2967,by decide⟩ = (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2967_0_0j0
  · exact n2967_0_0j1
  · exact n2967_0_0j2
  · exact n2967_0_0j3
  · exact n2967_0_0j4
  · exact n2967_0_0j5
  · exact n2967_0_0j6
  · exact n2967_0_0j7
  · exact n2967_0_0j8
  · exact n2967_0_0j9
  · exact n2967_0_0j10
private theorem n2968_0_0j0 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t0
private theorem n2968_0_0j1 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t1
private theorem n2968_0_0j2 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t2
private theorem n2968_0_0j3 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t3
private theorem n2968_0_0j5 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t5
private theorem n2968_0_0j6 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2968_0_0v (fun _ => activeSpan124) n2968_0_0t6
private theorem n2968_0_0j7 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t7
private theorem n2968_0_0j8 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t8
private theorem n2968_0_0j9 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2968_0_0v (by simp) n2968_0_0t9
private theorem n2968_0_0j4 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2968_valid endpointValue2969_valid endpointPass2968_4
private theorem n2968_0_0j10 : SpanFeatureComponent (atomOwner ⟨2968,by decide⟩) 124 (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2968_valid endpointValue2969_valid endpointPass2968_10
theorem atomReplay2968 : Numerics.SpanFeatureBounds (atomOwner ⟨2968,by decide⟩) (atomSpan ⟨2968,by decide⟩) (atomLeft ⟨2968,by decide⟩) (atomRight ⟨2968,by decide⟩) := by
  have hs : atomSpan ⟨2968,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2968,by decide⟩ = (⟨707608933,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2968,by decide⟩ = (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2968_0_0j0
  · exact n2968_0_0j1
  · exact n2968_0_0j2
  · exact n2968_0_0j3
  · exact n2968_0_0j4
  · exact n2968_0_0j5
  · exact n2968_0_0j6
  · exact n2968_0_0j7
  · exact n2968_0_0j8
  · exact n2968_0_0j9
  · exact n2968_0_0j10
private theorem n2969_0_0j0 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t0
private theorem n2969_0_0j1 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t1
private theorem n2969_0_0j2 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t2
private theorem n2969_0_0j3 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t3
private theorem n2969_0_0j5 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t5
private theorem n2969_0_0j6 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2969_0_0v (fun _ => activeSpan124) n2969_0_0t6
private theorem n2969_0_0j7 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t7
private theorem n2969_0_0j8 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t8
private theorem n2969_0_0j9 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2969_0_0v (by simp) n2969_0_0t9
private theorem n2969_0_0j4 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2969_valid endpointValue2970_valid endpointPass2969_4
private theorem n2969_0_0j10 : SpanFeatureComponent (atomOwner ⟨2969,by decide⟩) 124 (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) (⟨276413,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2969_valid endpointValue2970_valid endpointPass2969_10
theorem atomReplay2969 : Numerics.SpanFeatureBounds (atomOwner ⟨2969,by decide⟩) (atomSpan ⟨2969,by decide⟩) (atomLeft ⟨2969,by decide⟩) (atomRight ⟨2969,by decide⟩) := by
  have hs : atomSpan ⟨2969,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2969,by decide⟩ = (⟨1048315747,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2969,by decide⟩ = (⟨276413,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2969_0_0j0
  · exact n2969_0_0j1
  · exact n2969_0_0j2
  · exact n2969_0_0j3
  · exact n2969_0_0j4
  · exact n2969_0_0j5
  · exact n2969_0_0j6
  · exact n2969_0_0j7
  · exact n2969_0_0j8
  · exact n2969_0_0j9
  · exact n2969_0_0j10
private theorem n2970_0_0j0 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t0
private theorem n2970_0_0j1 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t1
private theorem n2970_0_0j2 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t2
private theorem n2970_0_0j3 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t3
private theorem n2970_0_0j5 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t5
private theorem n2970_0_0j6 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2970_0_0v (fun _ => activeSpan124) n2970_0_0t6
private theorem n2970_0_0j7 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t7
private theorem n2970_0_0j8 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t8
private theorem n2970_0_0j9 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2970_0_0v (by simp) n2970_0_0t9
private theorem n2970_0_0j4 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2970_valid endpointValue2971_valid endpointPass2970_4
private theorem n2970_0_0j10 : SpanFeatureComponent (atomOwner ⟨2970,by decide⟩) 124 (⟨276413,442368,by decide,by decide⟩ : ℚ) (⟨131041749,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2970_valid endpointValue2971_valid endpointPass2970_10
theorem atomReplay2970 : Numerics.SpanFeatureBounds (atomOwner ⟨2970,by decide⟩) (atomSpan ⟨2970,by decide⟩) (atomLeft ⟨2970,by decide⟩) (atomRight ⟨2970,by decide⟩) := by
  have hs : atomSpan ⟨2970,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2970,by decide⟩ = (⟨276413,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2970,by decide⟩ = (⟨131041749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2970_0_0j0
  · exact n2970_0_0j1
  · exact n2970_0_0j2
  · exact n2970_0_0j3
  · exact n2970_0_0j4
  · exact n2970_0_0j5
  · exact n2970_0_0j6
  · exact n2970_0_0j7
  · exact n2970_0_0j8
  · exact n2970_0_0j9
  · exact n2970_0_0j10
private theorem n2971_0_0j0 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t0
private theorem n2971_0_0j1 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t1
private theorem n2971_0_0j2 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t2
private theorem n2971_0_0j3 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t3
private theorem n2971_0_0j5 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t5
private theorem n2971_0_0j6 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2971_0_0v (fun _ => activeSpan124) n2971_0_0t6
private theorem n2971_0_0j7 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t7
private theorem n2971_0_0j8 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t8
private theorem n2971_0_0j9 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2971_0_0v (by simp) n2971_0_0t9
private theorem n2971_0_0j4 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2971_valid endpointValue2972_valid endpointPass2971_4
private theorem n2971_0_0j10 : SpanFeatureComponent (atomOwner ⟨2971,by decide⟩) 124 (⟨131041749,209715200,by decide,by decide⟩ : ℚ) (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2971_valid endpointValue2972_valid endpointPass2971_10
theorem atomReplay2971 : Numerics.SpanFeatureBounds (atomOwner ⟨2971,by decide⟩) (atomSpan ⟨2971,by decide⟩) (atomLeft ⟨2971,by decide⟩) (atomRight ⟨2971,by decide⟩) := by
  have hs : atomSpan ⟨2971,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2971,by decide⟩ = (⟨131041749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2971,by decide⟩ = (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2971_0_0j0
  · exact n2971_0_0j1
  · exact n2971_0_0j2
  · exact n2971_0_0j3
  · exact n2971_0_0j4
  · exact n2971_0_0j5
  · exact n2971_0_0j6
  · exact n2971_0_0j7
  · exact n2971_0_0j8
  · exact n2971_0_0j9
  · exact n2971_0_0j10
private theorem n2972_0_0j0 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t0
private theorem n2972_0_0j1 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t1
private theorem n2972_0_0j2 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t2
private theorem n2972_0_0j3 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t3
private theorem n2972_0_0j5 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t5
private theorem n2972_0_0j6 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2972_0_0v (fun _ => activeSpan124) n2972_0_0t6
private theorem n2972_0_0j7 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t7
private theorem n2972_0_0j8 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t8
private theorem n2972_0_0j9 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2972_0_0v (by simp) n2972_0_0t9
private theorem n2972_0_0j4 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2972_valid endpointValue2973_valid endpointPass2972_4
private theorem n2972_0_0j10 : SpanFeatureComponent (atomOwner ⟨2972,by decide⟩) 124 (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) (⟨442270891,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2972_valid endpointValue2973_valid endpointPass2972_10
theorem atomReplay2972 : Numerics.SpanFeatureBounds (atomOwner ⟨2972,by decide⟩) (atomSpan ⟨2972,by decide⟩) (atomLeft ⟨2972,by decide⟩) (atomRight ⟨2972,by decide⟩) := by
  have hs : atomSpan ⟨2972,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2972,by decide⟩ = (⟨1132207133,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2972,by decide⟩ = (⟨442270891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2972_0_0j0
  · exact n2972_0_0j1
  · exact n2972_0_0j2
  · exact n2972_0_0j3
  · exact n2972_0_0j4
  · exact n2972_0_0j5
  · exact n2972_0_0j6
  · exact n2972_0_0j7
  · exact n2972_0_0j8
  · exact n2972_0_0j9
  · exact n2972_0_0j10
private theorem n2973_0_0j0 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t0
private theorem n2973_0_0j1 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t1
private theorem n2973_0_0j2 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t2
private theorem n2973_0_0j3 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t3
private theorem n2973_0_0j5 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t5
private theorem n2973_0_0j6 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2973_0_0v (fun _ => activeSpan124) n2973_0_0t6
private theorem n2973_0_0j7 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t7
private theorem n2973_0_0j8 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t8
private theorem n2973_0_0j9 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2973_0_0v (by simp) n2973_0_0t9
private theorem n2973_0_0j4 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2973_valid endpointValue2974_valid endpointPass2973_4
private theorem n2973_0_0j10 : SpanFeatureComponent (atomOwner ⟨2973,by decide⟩) 124 (⟨442270891,707788800,by decide,by decide⟩ : ℚ) (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2973_valid endpointValue2974_valid endpointPass2973_10
theorem atomReplay2973 : Numerics.SpanFeatureBounds (atomOwner ⟨2973,by decide⟩) (atomSpan ⟨2973,by decide⟩) (atomLeft ⟨2973,by decide⟩) (atomRight ⟨2973,by decide⟩) := by
  have hs : atomSpan ⟨2973,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2973,by decide⟩ = (⟨442270891,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2973,by decide⟩ = (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2973_0_0j0
  · exact n2973_0_0j1
  · exact n2973_0_0j2
  · exact n2973_0_0j3
  · exact n2973_0_0j4
  · exact n2973_0_0j5
  · exact n2973_0_0j6
  · exact n2973_0_0j7
  · exact n2973_0_0j8
  · exact n2973_0_0j9
  · exact n2973_0_0j10
private theorem n2974_0_0j0 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t0
private theorem n2974_0_0j1 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t1
private theorem n2974_0_0j2 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t2
private theorem n2974_0_0j3 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t3
private theorem n2974_0_0j5 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t5
private theorem n2974_0_0j6 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2974_0_0v (fun _ => activeSpan124) n2974_0_0t6
private theorem n2974_0_0j7 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t7
private theorem n2974_0_0j8 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t8
private theorem n2974_0_0j9 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2974_0_0v (by simp) n2974_0_0t9
private theorem n2974_0_0j4 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2974_valid endpointValue2975_valid endpointPass2974_4
private theorem n2974_0_0j10 : SpanFeatureComponent (atomOwner ⟨2974,by decide⟩) 124 (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) (⟨409519,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2974_valid endpointValue2975_valid endpointPass2974_10
theorem atomReplay2974 : Numerics.SpanFeatureBounds (atomOwner ⟨2974,by decide⟩) (atomSpan ⟨2974,by decide⟩) (atomLeft ⟨2974,by decide⟩) (atomRight ⟨2974,by decide⟩) := by
  have hs : atomSpan ⟨2974,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2974,by decide⟩ = (⟨3538206109,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2974,by decide⟩ = (⟨409519,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2974_0_0j0
  · exact n2974_0_0j1
  · exact n2974_0_0j2
  · exact n2974_0_0j3
  · exact n2974_0_0j4
  · exact n2974_0_0j5
  · exact n2974_0_0j6
  · exact n2974_0_0j7
  · exact n2974_0_0j8
  · exact n2974_0_0j9
  · exact n2974_0_0j10
private theorem n2975_0_0j0 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t0
private theorem n2975_0_0j1 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t1
private theorem n2975_0_0j2 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t2
private theorem n2975_0_0j3 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t3
private theorem n2975_0_0j5 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t5
private theorem n2975_0_0j6 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes124) n2975_0_0v (fun _ => activeSpan124) n2975_0_0t6
private theorem n2975_0_0j7 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t7
private theorem n2975_0_0j8 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t8
private theorem n2975_0_0j9 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2975_0_0v (by simp) n2975_0_0t9
private theorem n2975_0_0j4 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion131.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2975_valid endpointValue2976_valid endpointPass2975_4
private theorem n2975_0_0j10 : SpanFeatureComponent (atomOwner ⟨2975,by decide⟩) 124 (⟨409519,655360,by decide,by decide⟩ : ℚ) (⟨141531251,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion379.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2975_valid endpointValue2976_valid endpointPass2975_10
theorem atomReplay2975 : Numerics.SpanFeatureBounds (atomOwner ⟨2975,by decide⟩) (atomSpan ⟨2975,by decide⟩) (atomLeft ⟨2975,by decide⟩) (atomRight ⟨2975,by decide⟩) := by
  have hs : atomSpan ⟨2975,by decide⟩ = 124 := by decide +kernel
  have hl : atomLeft ⟨2975,by decide⟩ = (⟨409519,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2975,by decide⟩ = (⟨141531251,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2975_0_0j0
  · exact n2975_0_0j1
  · exact n2975_0_0j2
  · exact n2975_0_0j3
  · exact n2975_0_0j4
  · exact n2975_0_0j5
  · exact n2975_0_0j6
  · exact n2975_0_0j7
  · exact n2975_0_0j8
  · exact n2975_0_0j9
  · exact n2975_0_0j10

theorem replayPart92 : CoversIndices AtomReplayed 2944 2976 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2944 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2944
  · intro h
    exact atomReplay2945
  · intro h
    exact atomReplay2946
  · intro h
    exact atomReplay2947
  · intro h
    exact atomReplay2948
  · intro h
    exact atomReplay2949
  · intro h
    exact atomReplay2950
  · intro h
    exact atomReplay2951
  · intro h
    exact atomReplay2952
  · intro h
    exact atomReplay2953
  · intro h
    exact atomReplay2954
  · intro h
    exact atomReplay2955
  · intro h
    exact atomReplay2956
  · intro h
    exact atomReplay2957
  · intro h
    exact atomReplay2958
  · intro h
    exact atomReplay2959
  · intro h
    exact atomReplay2960
  · intro h
    exact atomReplay2961
  · intro h
    exact atomReplay2962
  · intro h
    exact atomReplay2963
  · intro h
    exact atomReplay2964
  · intro h
    exact atomReplay2965
  · intro h
    exact atomReplay2966
  · intro h
    exact atomReplay2967
  · intro h
    exact atomReplay2968
  · intro h
    exact atomReplay2969
  · intro h
    exact atomReplay2970
  · intro h
    exact atomReplay2971
  · intro h
    exact atomReplay2972
  · intro h
    exact atomReplay2973
  · intro h
    exact atomReplay2974
  · intro h
    exact atomReplay2975
end Frankl.CertificateFeature
