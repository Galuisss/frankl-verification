import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part342
import Frankl.CertificateFeatureReplay.Part340
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part049
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10944_0_0j0 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t0
private theorem n10944_0_0j1 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t1
private theorem n10944_0_0j2 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t2
private theorem n10944_0_0j3 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t3
private theorem n10944_0_0j5 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t5
private theorem n10944_0_0j6 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10944_0_0v (fun _ => activeSpan138) n10944_0_0t6
private theorem n10944_0_0j7 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t7
private theorem n10944_0_0j8 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t8
private theorem n10944_0_0j9 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10944_0_0v (by simp) n10944_0_0t9
private theorem n10944_0_0j4 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion148.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10944_valid endpointValue10945_valid endpointPass10944_4
private theorem n10944_0_0j10 : SpanFeatureComponent (atomOwner ⟨10944,by decide⟩) 138 (⟨18110767,26214400,by decide,by decide⟩ : ℚ) (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion396.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10944_valid endpointValue10945_valid endpointPass10944_10
theorem atomReplay10944 : Numerics.SpanFeatureBounds (atomOwner ⟨10944,by decide⟩) (atomSpan ⟨10944,by decide⟩) (atomLeft ⟨10944,by decide⟩) (atomRight ⟨10944,by decide⟩) := by
  have hs : atomSpan ⟨10944,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10944,by decide⟩ = (⟨18110767,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10944,by decide⟩ = (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10944_0_0j0
  · exact n10944_0_0j1
  · exact n10944_0_0j2
  · exact n10944_0_0j3
  · exact n10944_0_0j4
  · exact n10944_0_0j5
  · exact n10944_0_0j6
  · exact n10944_0_0j7
  · exact n10944_0_0j8
  · exact n10944_0_0j9
  · exact n10944_0_0j10
private theorem n10945_0_0j0 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t0
private theorem n10945_0_0j1 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t1
private theorem n10945_0_0j2 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t2
private theorem n10945_0_0j3 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t3
private theorem n10945_0_0j5 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t5
private theorem n10945_0_0j6 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10945_0_0v (fun _ => activeSpan138) n10945_0_0t6
private theorem n10945_0_0j7 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t7
private theorem n10945_0_0j8 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t8
private theorem n10945_0_0j9 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10945_0_0v (by simp) n10945_0_0t9
private theorem n10945_0_0j4 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion148.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10945_valid endpointValue10946_valid endpointPass10945_4
private theorem n10945_0_0j10 : SpanFeatureComponent (atomOwner ⟨10945,by decide⟩) 138 (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion396.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10945_valid endpointValue10946_valid endpointPass10945_10
theorem atomReplay10945 : Numerics.SpanFeatureBounds (atomOwner ⟨10945,by decide⟩) (atomSpan ⟨10945,by decide⟩) (atomLeft ⟨10945,by decide⟩) (atomRight ⟨10945,by decide⟩) := by
  have hs : atomSpan ⟨10945,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10945,by decide⟩ = (⟨31295751083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10945,by decide⟩ = (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10945_0_0j0
  · exact n10945_0_0j1
  · exact n10945_0_0j2
  · exact n10945_0_0j3
  · exact n10945_0_0j4
  · exact n10945_0_0j5
  · exact n10945_0_0j6
  · exact n10945_0_0j7
  · exact n10945_0_0j8
  · exact n10945_0_0j9
  · exact n10945_0_0j10
private theorem n10946_0_0j0 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t0
private theorem n10946_0_0j1 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t1
private theorem n10946_0_0j2 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t2
private theorem n10946_0_0j3 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t3
private theorem n10946_0_0j5 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t5
private theorem n10946_0_0j6 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10946_0_0v (fun _ => activeSpan138) n10946_0_0t6
private theorem n10946_0_0j7 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t7
private theorem n10946_0_0j8 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t8
private theorem n10946_0_0j9 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10946_0_0v (by simp) n10946_0_0t9
private theorem n10946_0_0j4 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion148.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10946_valid endpointValue10947_valid endpointPass10946_4
private theorem n10946_0_0j10 : SpanFeatureComponent (atomOwner ⟨10946,by decide⟩) 138 (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion396.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10946_valid endpointValue10947_valid endpointPass10946_10
theorem atomReplay10946 : Numerics.SpanFeatureBounds (atomOwner ⟨10946,by decide⟩) (atomSpan ⟨10946,by decide⟩) (atomLeft ⟨10946,by decide⟩) (atomRight ⟨10946,by decide⟩) := by
  have hs : atomSpan ⟨10946,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10946,by decide⟩ = (⟨3912012233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10946,by decide⟩ = (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10946_0_0j0
  · exact n10946_0_0j1
  · exact n10946_0_0j2
  · exact n10946_0_0j3
  · exact n10946_0_0j4
  · exact n10946_0_0j5
  · exact n10946_0_0j6
  · exact n10946_0_0j7
  · exact n10946_0_0j8
  · exact n10946_0_0j9
  · exact n10946_0_0j10
private theorem n10947_0_0j0 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t0
private theorem n10947_0_0j1 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t1
private theorem n10947_0_0j2 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t2
private theorem n10947_0_0j3 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t3
private theorem n10947_0_0j4 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t4
private theorem n10947_0_0j5 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t5
private theorem n10947_0_0j6 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10947_0_0v (fun _ => activeSpan138) n10947_0_0t6
private theorem n10947_0_0j7 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t7
private theorem n10947_0_0j8 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t8
private theorem n10947_0_0j9 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t9
private theorem n10947_0_0j10 : SpanFeatureComponent (atomOwner ⟨10947,by decide⟩) 138 (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) (⟨7640819,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10947_0_0v (by simp) n10947_0_0t10
theorem atomReplay10947 : Numerics.SpanFeatureBounds (atomOwner ⟨10947,by decide⟩) (atomSpan ⟨10947,by decide⟩) (atomLeft ⟨10947,by decide⟩) (atomRight ⟨10947,by decide⟩) := by
  have hs : atomSpan ⟨10947,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10947,by decide⟩ = (⟨1159127619,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10947,by decide⟩ = (⟨7640819,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10947_0_0j0
  · exact n10947_0_0j1
  · exact n10947_0_0j2
  · exact n10947_0_0j3
  · exact n10947_0_0j4
  · exact n10947_0_0j5
  · exact n10947_0_0j6
  · exact n10947_0_0j7
  · exact n10947_0_0j8
  · exact n10947_0_0j9
  · exact n10947_0_0j10
private theorem n10948_0_0j0 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t0
private theorem n10948_0_0j1 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t1
private theorem n10948_0_0j2 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t2
private theorem n10948_0_0j3 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t3
private theorem n10948_0_0j4 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t4
private theorem n10948_0_0j5 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t5
private theorem n10948_0_0j6 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10948_0_0v (fun _ => activeSpan138) n10948_0_0t6
private theorem n10948_0_0j7 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t7
private theorem n10948_0_0j8 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t8
private theorem n10948_0_0j9 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t9
private theorem n10948_0_0j10 : SpanFeatureComponent (atomOwner ⟨10948,by decide⟩) 138 (⟨7640819,11059200,by decide,by decide⟩ : ℚ) (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10948_0_0v (by simp) n10948_0_0t10
theorem atomReplay10948 : Numerics.SpanFeatureBounds (atomOwner ⟨10948,by decide⟩) (atomSpan ⟨10948,by decide⟩) (atomLeft ⟨10948,by decide⟩) (atomRight ⟨10948,by decide⟩) := by
  have hs : atomSpan ⟨10948,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10948,by decide⟩ = (⟨7640819,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10948,by decide⟩ = (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10948_0_0j0
  · exact n10948_0_0j1
  · exact n10948_0_0j2
  · exact n10948_0_0j3
  · exact n10948_0_0j4
  · exact n10948_0_0j5
  · exact n10948_0_0j6
  · exact n10948_0_0j7
  · exact n10948_0_0j8
  · exact n10948_0_0j9
  · exact n10948_0_0j10
private theorem n10949_0_0j0 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t0
private theorem n10949_0_0j1 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t1
private theorem n10949_0_0j2 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t2
private theorem n10949_0_0j3 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t3
private theorem n10949_0_0j5 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t5
private theorem n10949_0_0j6 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10949_0_0v (fun _ => activeSpan138) n10949_0_0t6
private theorem n10949_0_0j7 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t7
private theorem n10949_0_0j8 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t8
private theorem n10949_0_0j9 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10949_0_0v (by simp) n10949_0_0t9
private theorem n10949_0_0j4 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion149.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10949_valid endpointValue10950_valid endpointPass10949_4
private theorem n10949_0_0j10 : SpanFeatureComponent (atomOwner ⟨10949,by decide⟩) 138 (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) (⟨144895813,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion397.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10949_valid endpointValue10950_valid endpointPass10949_10
theorem atomReplay10949 : Numerics.SpanFeatureBounds (atomOwner ⟨10949,by decide⟩) (atomSpan ⟨10949,by decide⟩) (atomLeft ⟨10949,by decide⟩) (atomRight ⟨10949,by decide⟩) := by
  have hs : atomSpan ⟨10949,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10949,by decide⟩ = (⟨31297144591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10949,by decide⟩ = (⟨144895813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10949_0_0j0
  · exact n10949_0_0j1
  · exact n10949_0_0j2
  · exact n10949_0_0j3
  · exact n10949_0_0j4
  · exact n10949_0_0j5
  · exact n10949_0_0j6
  · exact n10949_0_0j7
  · exact n10949_0_0j8
  · exact n10949_0_0j9
  · exact n10949_0_0j10
private theorem n10950_0_0j0 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t0
private theorem n10950_0_0j1 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t1
private theorem n10950_0_0j2 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t2
private theorem n10950_0_0j3 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t3
private theorem n10950_0_0j4 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t4
private theorem n10950_0_0j5 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t5
private theorem n10950_0_0j6 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10950_0_0v (fun _ => activeSpan138) n10950_0_0t6
private theorem n10950_0_0j7 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t7
private theorem n10950_0_0j8 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t8
private theorem n10950_0_0j9 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t9
private theorem n10950_0_0j10 : SpanFeatureComponent (atomOwner ⟨10950,by decide⟩) 138 (⟨144895813,209715200,by decide,by decide⟩ : ℚ) (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10950_0_0v (by simp) n10950_0_0t10
theorem atomReplay10950 : Numerics.SpanFeatureBounds (atomOwner ⟨10950,by decide⟩) (atomSpan ⟨10950,by decide⟩) (atomLeft ⟨10950,by decide⟩) (atomRight ⟨10950,by decide⟩) := by
  have hs : atomSpan ⟨10950,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10950,by decide⟩ = (⟨144895813,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10950,by decide⟩ = (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10950_0_0j0
  · exact n10950_0_0j1
  · exact n10950_0_0j2
  · exact n10950_0_0j3
  · exact n10950_0_0j4
  · exact n10950_0_0j5
  · exact n10950_0_0j6
  · exact n10950_0_0j7
  · exact n10950_0_0j8
  · exact n10950_0_0j9
  · exact n10950_0_0j10
private theorem n10951_0_0j0 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t0
private theorem n10951_0_0j1 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t1
private theorem n10951_0_0j2 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t2
private theorem n10951_0_0j3 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t3
private theorem n10951_0_0j5 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t5
private theorem n10951_0_0j6 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10951_0_0v (fun _ => activeSpan138) n10951_0_0t6
private theorem n10951_0_0j7 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t7
private theorem n10951_0_0j8 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t8
private theorem n10951_0_0j9 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10951_0_0v (by simp) n10951_0_0t9
private theorem n10951_0_0j4 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion150.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10951_valid endpointValue10952_valid endpointPass10951_4
private theorem n10951_0_0j10 : SpanFeatureComponent (atomOwner ⟨10951,by decide⟩) 138 (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) (⟨489034387,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion398.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10951_valid endpointValue10952_valid endpointPass10951_10
theorem atomReplay10951 : Numerics.SpanFeatureBounds (atomOwner ⟨10951,by decide⟩) (atomSpan ⟨10951,by decide⟩) (atomLeft ⟨10951,by decide⟩) (atomRight ⟨10951,by decide⟩) := by
  have hs : atomSpan ⟨10951,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10951,by decide⟩ = (⟨31297847669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10951,by decide⟩ = (⟨489034387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10951_0_0j0
  · exact n10951_0_0j1
  · exact n10951_0_0j2
  · exact n10951_0_0j3
  · exact n10951_0_0j4
  · exact n10951_0_0j5
  · exact n10951_0_0j6
  · exact n10951_0_0j7
  · exact n10951_0_0j8
  · exact n10951_0_0j9
  · exact n10951_0_0j10
private theorem n10952_0_0j0 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t0
private theorem n10952_0_0j1 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t1
private theorem n10952_0_0j2 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t2
private theorem n10952_0_0j3 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t3
private theorem n10952_0_0j4 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t4
private theorem n10952_0_0j5 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t5
private theorem n10952_0_0j6 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10952_0_0v (fun _ => activeSpan138) n10952_0_0t6
private theorem n10952_0_0j7 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t7
private theorem n10952_0_0j8 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t8
private theorem n10952_0_0j9 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t9
private theorem n10952_0_0j10 : SpanFeatureComponent (atomOwner ⟨10952,by decide⟩) 138 (⟨489034387,707788800,by decide,by decide⟩ : ℚ) (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10952_0_0v (by simp) n10952_0_0t10
theorem atomReplay10952 : Numerics.SpanFeatureBounds (atomOwner ⟨10952,by decide⟩) (atomSpan ⟨10952,by decide⟩) (atomLeft ⟨10952,by decide⟩) (atomRight ⟨10952,by decide⟩) := by
  have hs : atomSpan ⟨10952,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10952,by decide⟩ = (⟨489034387,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10952,by decide⟩ = (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10952_0_0j0
  · exact n10952_0_0j1
  · exact n10952_0_0j2
  · exact n10952_0_0j3
  · exact n10952_0_0j4
  · exact n10952_0_0j5
  · exact n10952_0_0j6
  · exact n10952_0_0j7
  · exact n10952_0_0j8
  · exact n10952_0_0j9
  · exact n10952_0_0j10
private theorem n10953_0_0j0 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t0
private theorem n10953_0_0j1 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t1
private theorem n10953_0_0j2 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t2
private theorem n10953_0_0j3 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t3
private theorem n10953_0_0j5 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t5
private theorem n10953_0_0j6 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10953_0_0v (fun _ => activeSpan138) n10953_0_0t6
private theorem n10953_0_0j7 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t7
private theorem n10953_0_0j8 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t8
private theorem n10953_0_0j9 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10953_0_0v (by simp) n10953_0_0t9
private theorem n10953_0_0j4 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10953_valid endpointValue10954_valid endpointPass10953_4
private theorem n10953_0_0j10 : SpanFeatureComponent (atomOwner ⟨10953,by decide⟩) 138 (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10953_valid endpointValue10954_valid endpointPass10953_10
theorem atomReplay10953 : Numerics.SpanFeatureBounds (atomOwner ⟨10953,by decide⟩) (atomSpan ⟨10953,by decide⟩) (atomLeft ⟨10953,by decide⟩) (atomRight ⟨10953,by decide⟩) := by
  have hs : atomSpan ⟨10953,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10953,by decide⟩ = (⟨1159205737,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10953,by decide⟩ = (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10953_0_0j0
  · exact n10953_0_0j1
  · exact n10953_0_0j2
  · exact n10953_0_0j3
  · exact n10953_0_0j4
  · exact n10953_0_0j5
  · exact n10953_0_0j6
  · exact n10953_0_0j7
  · exact n10953_0_0j8
  · exact n10953_0_0j9
  · exact n10953_0_0j10
private theorem n10954_0_0j0 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t0
private theorem n10954_0_0j1 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t1
private theorem n10954_0_0j2 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t2
private theorem n10954_0_0j3 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t3
private theorem n10954_0_0j5 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t5
private theorem n10954_0_0j6 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10954_0_0v (fun _ => activeSpan138) n10954_0_0t6
private theorem n10954_0_0j7 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t7
private theorem n10954_0_0j8 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t8
private theorem n10954_0_0j9 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10954_0_0v (by simp) n10954_0_0t9
private theorem n10954_0_0j4 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10954_valid endpointValue10955_valid endpointPass10954_4
private theorem n10954_0_0j10 : SpanFeatureComponent (atomOwner ⟨10954,by decide⟩) 138 (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10954_valid endpointValue10955_valid endpointPass10954_10
theorem atomReplay10954 : Numerics.SpanFeatureBounds (atomOwner ⟨10954,by decide⟩) (atomSpan ⟨10954,by decide⟩) (atomLeft ⟨10954,by decide⟩) (atomRight ⟨10954,by decide⟩) := by
  have hs : atomSpan ⟨10954,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10954,by decide⟩ = (⟨3912363757,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10954,by decide⟩ = (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10954_0_0j0
  · exact n10954_0_0j1
  · exact n10954_0_0j2
  · exact n10954_0_0j3
  · exact n10954_0_0j4
  · exact n10954_0_0j5
  · exact n10954_0_0j6
  · exact n10954_0_0j7
  · exact n10954_0_0j8
  · exact n10954_0_0j9
  · exact n10954_0_0j10
private theorem n10955_0_0j0 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t0
private theorem n10955_0_0j1 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t1
private theorem n10955_0_0j2 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t2
private theorem n10955_0_0j3 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t3
private theorem n10955_0_0j5 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t5
private theorem n10955_0_0j6 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10955_0_0v (fun _ => activeSpan138) n10955_0_0t6
private theorem n10955_0_0j7 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t7
private theorem n10955_0_0j8 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t8
private theorem n10955_0_0j9 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10955_0_0v (by simp) n10955_0_0t9
private theorem n10955_0_0j4 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10955_valid endpointValue10956_valid endpointPass10955_4
private theorem n10955_0_0j10 : SpanFeatureComponent (atomOwner ⟨10955,by decide⟩) 138 (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) (⟨2264151,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10955_valid endpointValue10956_valid endpointPass10955_10
theorem atomReplay10955 : Numerics.SpanFeatureBounds (atomOwner ⟨10955,by decide⟩) (atomSpan ⟨10955,by decide⟩) (atomLeft ⟨10955,by decide⟩) (atomRight ⟨10955,by decide⟩) := by
  have hs : atomSpan ⟨10955,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10955,by decide⟩ = (⟨31299266233,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10955,by decide⟩ = (⟨2264151,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10955_0_0j0
  · exact n10955_0_0j1
  · exact n10955_0_0j2
  · exact n10955_0_0j3
  · exact n10955_0_0j4
  · exact n10955_0_0j5
  · exact n10955_0_0j6
  · exact n10955_0_0j7
  · exact n10955_0_0j8
  · exact n10955_0_0j9
  · exact n10955_0_0j10
private theorem n10956_0_0j0 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t0
private theorem n10956_0_0j1 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t1
private theorem n10956_0_0j2 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t2
private theorem n10956_0_0j3 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t3
private theorem n10956_0_0j5 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t5
private theorem n10956_0_0j6 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10956_0_0v (fun _ => activeSpan138) n10956_0_0t6
private theorem n10956_0_0j7 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t7
private theorem n10956_0_0j8 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t8
private theorem n10956_0_0j9 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10956_0_0v (by simp) n10956_0_0t9
private theorem n10956_0_0j4 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10956_valid endpointValue10957_valid endpointPass10956_4
private theorem n10956_0_0j10 : SpanFeatureComponent (atomOwner ⟨10956,by decide⟩) 138 (⟨2264151,3276800,by decide,by decide⟩ : ℚ) (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10956_valid endpointValue10957_valid endpointPass10956_10
theorem atomReplay10956 : Numerics.SpanFeatureBounds (atomOwner ⟨10956,by decide⟩) (atomSpan ⟨10956,by decide⟩) (atomLeft ⟨10956,by decide⟩) (atomRight ⟨10956,by decide⟩) := by
  have hs : atomSpan ⟨10956,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10956,by decide⟩ = (⟨2264151,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10956,by decide⟩ = (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10956_0_0j0
  · exact n10956_0_0j1
  · exact n10956_0_0j2
  · exact n10956_0_0j3
  · exact n10956_0_0j4
  · exact n10956_0_0j5
  · exact n10956_0_0j6
  · exact n10956_0_0j7
  · exact n10956_0_0j8
  · exact n10956_0_0j9
  · exact n10956_0_0j10
private theorem n10957_0_0j0 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t0
private theorem n10957_0_0j1 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t1
private theorem n10957_0_0j2 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t2
private theorem n10957_0_0j3 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t3
private theorem n10957_0_0j5 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t5
private theorem n10957_0_0j6 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10957_0_0v (fun _ => activeSpan138) n10957_0_0t6
private theorem n10957_0_0j7 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t7
private theorem n10957_0_0j8 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t8
private theorem n10957_0_0j9 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10957_0_0v (by simp) n10957_0_0t9
private theorem n10957_0_0j4 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10957_valid endpointValue10958_valid endpointPass10957_4
private theorem n10957_0_0j10 : SpanFeatureComponent (atomOwner ⟨10957,by decide⟩) 138 (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) (⟨489079097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10957_valid endpointValue10958_valid endpointPass10957_10
theorem atomReplay10957 : Numerics.SpanFeatureBounds (atomOwner ⟨10957,by decide⟩) (atomSpan ⟨10957,by decide⟩) (atomLeft ⟨10957,by decide⟩) (atomRight ⟨10957,by decide⟩) := by
  have hs : atomSpan ⟨10957,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10957,by decide⟩ = (⟨3912542603,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10957,by decide⟩ = (⟨489079097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10957_0_0j0
  · exact n10957_0_0j1
  · exact n10957_0_0j2
  · exact n10957_0_0j3
  · exact n10957_0_0j4
  · exact n10957_0_0j5
  · exact n10957_0_0j6
  · exact n10957_0_0j7
  · exact n10957_0_0j8
  · exact n10957_0_0j9
  · exact n10957_0_0j10
private theorem n10958_0_0j0 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t0
private theorem n10958_0_0j1 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t1
private theorem n10958_0_0j2 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t2
private theorem n10958_0_0j3 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t3
private theorem n10958_0_0j5 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t5
private theorem n10958_0_0j6 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10958_0_0v (fun _ => activeSpan138) n10958_0_0t6
private theorem n10958_0_0j7 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t7
private theorem n10958_0_0j8 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t8
private theorem n10958_0_0j9 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10958_0_0v (by simp) n10958_0_0t9
private theorem n10958_0_0j4 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10958_valid endpointValue10959_valid endpointPass10958_4
private theorem n10958_0_0j10 : SpanFeatureComponent (atomOwner ⟨10958,by decide⟩) 138 (⟨489079097,707788800,by decide,by decide⟩ : ℚ) (⟨144915683,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10958_valid endpointValue10959_valid endpointPass10958_10
theorem atomReplay10958 : Numerics.SpanFeatureBounds (atomOwner ⟨10958,by decide⟩) (atomSpan ⟨10958,by decide⟩) (atomLeft ⟨10958,by decide⟩) (atomRight ⟨10958,by decide⟩) := by
  have hs : atomSpan ⟨10958,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10958,by decide⟩ = (⟨489079097,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10958,by decide⟩ = (⟨144915683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10958_0_0j0
  · exact n10958_0_0j1
  · exact n10958_0_0j2
  · exact n10958_0_0j3
  · exact n10958_0_0j4
  · exact n10958_0_0j5
  · exact n10958_0_0j6
  · exact n10958_0_0j7
  · exact n10958_0_0j8
  · exact n10958_0_0j9
  · exact n10958_0_0j10
private theorem n10959_0_0j0 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t0
private theorem n10959_0_0j1 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t1
private theorem n10959_0_0j2 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t2
private theorem n10959_0_0j3 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t3
private theorem n10959_0_0j5 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t5
private theorem n10959_0_0j6 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10959_0_0v (fun _ => activeSpan138) n10959_0_0t6
private theorem n10959_0_0j7 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t7
private theorem n10959_0_0j8 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t8
private theorem n10959_0_0j9 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10959_0_0v (by simp) n10959_0_0t9
private theorem n10959_0_0j4 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10959_valid endpointValue10960_valid endpointPass10959_4
private theorem n10959_0_0j10 : SpanFeatureComponent (atomOwner ⟨10959,by decide⟩) 138 (⟨144915683,209715200,by decide,by decide⟩ : ℚ) (⟨955277,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10959_valid endpointValue10960_valid endpointPass10959_10
theorem atomReplay10959 : Numerics.SpanFeatureBounds (atomOwner ⟨10959,by decide⟩) (atomSpan ⟨10959,by decide⟩) (atomLeft ⟨10959,by decide⟩) (atomRight ⟨10959,by decide⟩) := by
  have hs : atomSpan ⟨10959,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10959,by decide⟩ = (⟨144915683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10959,by decide⟩ = (⟨955277,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10959_0_0j0
  · exact n10959_0_0j1
  · exact n10959_0_0j2
  · exact n10959_0_0j3
  · exact n10959_0_0j4
  · exact n10959_0_0j5
  · exact n10959_0_0j6
  · exact n10959_0_0j7
  · exact n10959_0_0j8
  · exact n10959_0_0j9
  · exact n10959_0_0j10
private theorem n10960_0_0j0 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t0
private theorem n10960_0_0j1 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t1
private theorem n10960_0_0j2 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t2
private theorem n10960_0_0j3 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t3
private theorem n10960_0_0j5 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t5
private theorem n10960_0_0j6 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10960_0_0v (fun _ => activeSpan138) n10960_0_0t6
private theorem n10960_0_0j7 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t7
private theorem n10960_0_0j8 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t8
private theorem n10960_0_0j9 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10960_0_0v (by simp) n10960_0_0t9
private theorem n10960_0_0j4 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10960_valid endpointValue10961_valid endpointPass10960_4
private theorem n10960_0_0j10 : SpanFeatureComponent (atomOwner ⟨10960,by decide⟩) 138 (⟨955277,1382400,by decide,by decide⟩ : ℚ) (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10960_valid endpointValue10961_valid endpointPass10960_10
theorem atomReplay10960 : Numerics.SpanFeatureBounds (atomOwner ⟨10960,by decide⟩) (atomSpan ⟨10960,by decide⟩) (atomLeft ⟨10960,by decide⟩) (atomRight ⟨10960,by decide⟩) := by
  have hs : atomSpan ⟨10960,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10960,by decide⟩ = (⟨955277,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10960,by decide⟩ = (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10960_0_0j0
  · exact n10960_0_0j1
  · exact n10960_0_0j2
  · exact n10960_0_0j3
  · exact n10960_0_0j4
  · exact n10960_0_0j5
  · exact n10960_0_0j6
  · exact n10960_0_0j7
  · exact n10960_0_0j8
  · exact n10960_0_0j9
  · exact n10960_0_0j10
private theorem n10961_0_0j0 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t0
private theorem n10961_0_0j1 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t1
private theorem n10961_0_0j2 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t2
private theorem n10961_0_0j3 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t3
private theorem n10961_0_0j5 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t5
private theorem n10961_0_0j6 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10961_0_0v (fun _ => activeSpan138) n10961_0_0t6
private theorem n10961_0_0j7 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t7
private theorem n10961_0_0j8 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t8
private theorem n10961_0_0j9 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10961_0_0v (by simp) n10961_0_0t9
private theorem n10961_0_0j4 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10961_valid endpointValue10962_valid endpointPass10961_4
private theorem n10961_0_0j10 : SpanFeatureComponent (atomOwner ⟨10961,by decide⟩) 138 (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) (⟨18115733,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10961_valid endpointValue10962_valid endpointPass10961_10
theorem atomReplay10961 : Numerics.SpanFeatureBounds (atomOwner ⟨10961,by decide⟩) (atomSpan ⟨10961,by decide⟩) (atomLeft ⟨10961,by decide⟩) (atomRight ⟨10961,by decide⟩) := by
  have hs : atomSpan ⟨10961,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10961,by decide⟩ = (⟨3912906223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10961,by decide⟩ = (⟨18115733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10961_0_0j0
  · exact n10961_0_0j1
  · exact n10961_0_0j2
  · exact n10961_0_0j3
  · exact n10961_0_0j4
  · exact n10961_0_0j5
  · exact n10961_0_0j6
  · exact n10961_0_0j7
  · exact n10961_0_0j8
  · exact n10961_0_0j9
  · exact n10961_0_0j10
private theorem n10962_0_0j0 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t0
private theorem n10962_0_0j1 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t1
private theorem n10962_0_0j2 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t2
private theorem n10962_0_0j3 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t3
private theorem n10962_0_0j5 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t5
private theorem n10962_0_0j6 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10962_0_0v (fun _ => activeSpan138) n10962_0_0t6
private theorem n10962_0_0j7 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t7
private theorem n10962_0_0j8 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t8
private theorem n10962_0_0j9 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10962_0_0v (by simp) n10962_0_0t9
private theorem n10962_0_0j4 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10962_valid endpointValue10963_valid endpointPass10962_4
private theorem n10962_0_0j10 : SpanFeatureComponent (atomOwner ⟨10962,by decide⟩) 138 (⟨18115733,26214400,by decide,by decide⟩ : ℚ) (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10962_valid endpointValue10963_valid endpointPass10962_10
theorem atomReplay10962 : Numerics.SpanFeatureBounds (atomOwner ⟨10962,by decide⟩) (atomSpan ⟨10962,by decide⟩) (atomLeft ⟨10962,by decide⟩) (atomRight ⟨10962,by decide⟩) := by
  have hs : atomSpan ⟨10962,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10962,by decide⟩ = (⟨18115733,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10962,by decide⟩ = (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10962_0_0j0
  · exact n10962_0_0j1
  · exact n10962_0_0j2
  · exact n10962_0_0j3
  · exact n10962_0_0j4
  · exact n10962_0_0j5
  · exact n10962_0_0j6
  · exact n10962_0_0j7
  · exact n10962_0_0j8
  · exact n10962_0_0j9
  · exact n10962_0_0j10
private theorem n10963_0_0j0 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t0
private theorem n10963_0_0j1 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t1
private theorem n10963_0_0j2 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t2
private theorem n10963_0_0j3 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t3
private theorem n10963_0_0j5 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t5
private theorem n10963_0_0j6 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10963_0_0v (fun _ => activeSpan138) n10963_0_0t6
private theorem n10963_0_0j7 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t7
private theorem n10963_0_0j8 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t8
private theorem n10963_0_0j9 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10963_0_0v (by simp) n10963_0_0t9
private theorem n10963_0_0j4 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10963_valid endpointValue10964_valid endpointPass10963_4
private theorem n10963_0_0j10 : SpanFeatureComponent (atomOwner ⟨10963,by decide⟩) 138 (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) (⟨61143499,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10963_valid endpointValue10964_valid endpointPass10963_10
theorem atomReplay10963 : Numerics.SpanFeatureBounds (atomOwner ⟨10963,by decide⟩) (atomSpan ⟨10963,by decide⟩) (atomLeft ⟨10963,by decide⟩) (atomRight ⟨10963,by decide⟩) := by
  have hs : atomSpan ⟨10963,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10963,by decide⟩ = (⟨3913090901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10963,by decide⟩ = (⟨61143499,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10963_0_0j0
  · exact n10963_0_0j1
  · exact n10963_0_0j2
  · exact n10963_0_0j3
  · exact n10963_0_0j4
  · exact n10963_0_0j5
  · exact n10963_0_0j6
  · exact n10963_0_0j7
  · exact n10963_0_0j8
  · exact n10963_0_0j9
  · exact n10963_0_0j10
private theorem n10964_0_0j0 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t0
private theorem n10964_0_0j1 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t1
private theorem n10964_0_0j2 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t2
private theorem n10964_0_0j3 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t3
private theorem n10964_0_0j5 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t5
private theorem n10964_0_0j6 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10964_0_0v (fun _ => activeSpan138) n10964_0_0t6
private theorem n10964_0_0j7 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t7
private theorem n10964_0_0j8 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t8
private theorem n10964_0_0j9 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10964_0_0v (by simp) n10964_0_0t9
private theorem n10964_0_0j4 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10964_valid endpointValue10965_valid endpointPass10964_4
private theorem n10964_0_0j10 : SpanFeatureComponent (atomOwner ⟨10964,by decide⟩) 138 (⟨61143499,88473600,by decide,by decide⟩ : ℚ) (⟨144936201,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10964_valid endpointValue10965_valid endpointPass10964_10
theorem atomReplay10964 : Numerics.SpanFeatureBounds (atomOwner ⟨10964,by decide⟩) (atomSpan ⟨10964,by decide⟩) (atomLeft ⟨10964,by decide⟩) (atomRight ⟨10964,by decide⟩) := by
  have hs : atomSpan ⟨10964,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10964,by decide⟩ = (⟨61143499,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10964,by decide⟩ = (⟨144936201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10964_0_0j0
  · exact n10964_0_0j1
  · exact n10964_0_0j2
  · exact n10964_0_0j3
  · exact n10964_0_0j4
  · exact n10964_0_0j5
  · exact n10964_0_0j6
  · exact n10964_0_0j7
  · exact n10964_0_0j8
  · exact n10964_0_0j9
  · exact n10964_0_0j10
private theorem n10965_0_0j0 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t0
private theorem n10965_0_0j1 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t1
private theorem n10965_0_0j2 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t2
private theorem n10965_0_0j3 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t3
private theorem n10965_0_0j5 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t5
private theorem n10965_0_0j6 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10965_0_0v (fun _ => activeSpan138) n10965_0_0t6
private theorem n10965_0_0j7 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t7
private theorem n10965_0_0j8 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t8
private theorem n10965_0_0j9 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10965_0_0v (by simp) n10965_0_0t9
private theorem n10965_0_0j4 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10965_valid endpointValue10966_valid endpointPass10965_4
private theorem n10965_0_0j10 : SpanFeatureComponent (atomOwner ⟨10965,by decide⟩) 138 (⟨144936201,209715200,by decide,by decide⟩ : ℚ) (⟨489171421,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10965_valid endpointValue10966_valid endpointPass10965_10
theorem atomReplay10965 : Numerics.SpanFeatureBounds (atomOwner ⟨10965,by decide⟩) (atomSpan ⟨10965,by decide⟩) (atomLeft ⟨10965,by decide⟩) (atomRight ⟨10965,by decide⟩) := by
  have hs : atomSpan ⟨10965,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10965,by decide⟩ = (⟨144936201,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10965,by decide⟩ = (⟨489171421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10965_0_0j0
  · exact n10965_0_0j1
  · exact n10965_0_0j2
  · exact n10965_0_0j3
  · exact n10965_0_0j4
  · exact n10965_0_0j5
  · exact n10965_0_0j6
  · exact n10965_0_0j7
  · exact n10965_0_0j8
  · exact n10965_0_0j9
  · exact n10965_0_0j10
private theorem n10966_0_0j0 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t0
private theorem n10966_0_0j1 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t1
private theorem n10966_0_0j2 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t2
private theorem n10966_0_0j3 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t3
private theorem n10966_0_0j5 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t5
private theorem n10966_0_0j6 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10966_0_0v (fun _ => activeSpan138) n10966_0_0t6
private theorem n10966_0_0j7 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t7
private theorem n10966_0_0j8 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t8
private theorem n10966_0_0j9 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10966_0_0v (by simp) n10966_0_0t9
private theorem n10966_0_0j4 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10966_valid endpointValue10967_valid endpointPass10966_4
private theorem n10966_0_0j10 : SpanFeatureComponent (atomOwner ⟨10966,by decide⟩) 138 (⟨489171421,707788800,by decide,by decide⟩ : ℚ) (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10966_valid endpointValue10967_valid endpointPass10966_10
theorem atomReplay10966 : Numerics.SpanFeatureBounds (atomOwner ⟨10966,by decide⟩) (atomSpan ⟨10966,by decide⟩) (atomLeft ⟨10966,by decide⟩) (atomRight ⟨10966,by decide⟩) := by
  have hs : atomSpan ⟨10966,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10966,by decide⟩ = (⟨489171421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10966,by decide⟩ = (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10966_0_0j0
  · exact n10966_0_0j1
  · exact n10966_0_0j2
  · exact n10966_0_0j3
  · exact n10966_0_0j4
  · exact n10966_0_0j5
  · exact n10966_0_0j6
  · exact n10966_0_0j7
  · exact n10966_0_0j8
  · exact n10966_0_0j9
  · exact n10966_0_0j10
private theorem n10967_0_0j0 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t0
private theorem n10967_0_0j1 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t1
private theorem n10967_0_0j2 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t2
private theorem n10967_0_0j3 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t3
private theorem n10967_0_0j5 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t5
private theorem n10967_0_0j6 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10967_0_0v (fun _ => activeSpan138) n10967_0_0t6
private theorem n10967_0_0j7 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t7
private theorem n10967_0_0j8 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t8
private theorem n10967_0_0j9 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10967_0_0v (by simp) n10967_0_0t9
private theorem n10967_0_0j4 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10967_valid endpointValue10968_valid endpointPass10967_4
private theorem n10967_0_0j10 : SpanFeatureComponent (atomOwner ⟨10967,by decide⟩) 138 (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) (⟨283099,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10967_valid endpointValue10968_valid endpointPass10967_10
theorem atomReplay10967 : Numerics.SpanFeatureBounds (atomOwner ⟨10967,by decide⟩) (atomSpan ⟨10967,by decide⟩) (atomLeft ⟨10967,by decide⟩) (atomRight ⟨10967,by decide⟩) := by
  have hs : atomSpan ⟨10967,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10967,by decide⟩ = (⟨3913465753,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10967,by decide⟩ = (⟨283099,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10967_0_0j0
  · exact n10967_0_0j1
  · exact n10967_0_0j2
  · exact n10967_0_0j3
  · exact n10967_0_0j4
  · exact n10967_0_0j5
  · exact n10967_0_0j6
  · exact n10967_0_0j7
  · exact n10967_0_0j8
  · exact n10967_0_0j9
  · exact n10967_0_0j10
private theorem n10968_0_0j0 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t0
private theorem n10968_0_0j1 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t1
private theorem n10968_0_0j2 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t2
private theorem n10968_0_0j3 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t3
private theorem n10968_0_0j5 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t5
private theorem n10968_0_0j6 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10968_0_0v (fun _ => activeSpan138) n10968_0_0t6
private theorem n10968_0_0j7 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t7
private theorem n10968_0_0j8 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t8
private theorem n10968_0_0j9 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10968_0_0v (by simp) n10968_0_0t9
private theorem n10968_0_0j4 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10968_valid endpointValue10969_valid endpointPass10968_4
private theorem n10968_0_0j10 : SpanFeatureComponent (atomOwner ⟨10968,by decide⟩) 138 (⟨283099,409600,by decide,by decide⟩ : ℚ) (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10968_valid endpointValue10969_valid endpointPass10968_10
theorem atomReplay10968 : Numerics.SpanFeatureBounds (atomOwner ⟨10968,by decide⟩) (atomSpan ⟨10968,by decide⟩) (atomLeft ⟨10968,by decide⟩) (atomRight ⟨10968,by decide⟩) := by
  have hs : atomSpan ⟨10968,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10968,by decide⟩ = (⟨283099,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10968,by decide⟩ = (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10968_0_0j0
  · exact n10968_0_0j1
  · exact n10968_0_0j2
  · exact n10968_0_0j3
  · exact n10968_0_0j4
  · exact n10968_0_0j5
  · exact n10968_0_0j6
  · exact n10968_0_0j7
  · exact n10968_0_0j8
  · exact n10968_0_0j9
  · exact n10968_0_0j10
private theorem n10969_0_0j0 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t0
private theorem n10969_0_0j1 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t1
private theorem n10969_0_0j2 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t2
private theorem n10969_0_0j3 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t3
private theorem n10969_0_0j5 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t5
private theorem n10969_0_0j6 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10969_0_0v (fun _ => activeSpan138) n10969_0_0t6
private theorem n10969_0_0j7 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t7
private theorem n10969_0_0j8 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t8
private theorem n10969_0_0j9 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10969_0_0v (by simp) n10969_0_0t9
private theorem n10969_0_0j4 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10969_valid endpointValue10970_valid endpointPass10969_4
private theorem n10969_0_0j10 : SpanFeatureComponent (atomOwner ⟨10969,by decide⟩) 138 (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) (⟨489218939,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10969_valid endpointValue10970_valid endpointPass10969_10
theorem atomReplay10969 : Numerics.SpanFeatureBounds (atomOwner ⟨10969,by decide⟩) (atomSpan ⟨10969,by decide⟩) (atomLeft ⟨10969,by decide⟩) (atomRight ⟨10969,by decide⟩) := by
  have hs : atomSpan ⟨10969,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10969,by decide⟩ = (⟨3913655831,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10969,by decide⟩ = (⟨489218939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10969_0_0j0
  · exact n10969_0_0j1
  · exact n10969_0_0j2
  · exact n10969_0_0j3
  · exact n10969_0_0j4
  · exact n10969_0_0j5
  · exact n10969_0_0j6
  · exact n10969_0_0j7
  · exact n10969_0_0j8
  · exact n10969_0_0j9
  · exact n10969_0_0j10
private theorem n10970_0_0j0 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t0
private theorem n10970_0_0j1 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t1
private theorem n10970_0_0j2 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t2
private theorem n10970_0_0j3 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t3
private theorem n10970_0_0j5 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t5
private theorem n10970_0_0j6 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10970_0_0v (fun _ => activeSpan138) n10970_0_0t6
private theorem n10970_0_0j7 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t7
private theorem n10970_0_0j8 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t8
private theorem n10970_0_0j9 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10970_0_0v (by simp) n10970_0_0t9
private theorem n10970_0_0j4 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10970_valid endpointValue10971_valid endpointPass10970_4
private theorem n10970_0_0j10 : SpanFeatureComponent (atomOwner ⟨10970,by decide⟩) 138 (⟨489218939,707788800,by decide,by decide⟩ : ℚ) (⟨144957319,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10970_valid endpointValue10971_valid endpointPass10970_10
theorem atomReplay10970 : Numerics.SpanFeatureBounds (atomOwner ⟨10970,by decide⟩) (atomSpan ⟨10970,by decide⟩) (atomLeft ⟨10970,by decide⟩) (atomRight ⟨10970,by decide⟩) := by
  have hs : atomSpan ⟨10970,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10970,by decide⟩ = (⟨489218939,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10970,by decide⟩ = (⟨144957319,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10970_0_0j0
  · exact n10970_0_0j1
  · exact n10970_0_0j2
  · exact n10970_0_0j3
  · exact n10970_0_0j4
  · exact n10970_0_0j5
  · exact n10970_0_0j6
  · exact n10970_0_0j7
  · exact n10970_0_0j8
  · exact n10970_0_0j9
  · exact n10970_0_0j10
private theorem n10971_0_0j0 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t0
private theorem n10971_0_0j1 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t1
private theorem n10971_0_0j2 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t2
private theorem n10971_0_0j3 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t3
private theorem n10971_0_0j5 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t5
private theorem n10971_0_0j6 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10971_0_0v (fun _ => activeSpan138) n10971_0_0t6
private theorem n10971_0_0j7 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t7
private theorem n10971_0_0j8 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t8
private theorem n10971_0_0j9 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10971_0_0v (by simp) n10971_0_0t9
private theorem n10971_0_0j4 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10971_valid endpointValue10972_valid endpointPass10971_4
private theorem n10971_0_0j10 : SpanFeatureComponent (atomOwner ⟨10971,by decide⟩) 138 (⟨144957319,209715200,by decide,by decide⟩ : ℚ) (⟨61155377,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10971_valid endpointValue10972_valid endpointPass10971_10
theorem atomReplay10971 : Numerics.SpanFeatureBounds (atomOwner ⟨10971,by decide⟩) (atomSpan ⟨10971,by decide⟩) (atomLeft ⟨10971,by decide⟩) (atomRight ⟨10971,by decide⟩) := by
  have hs : atomSpan ⟨10971,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10971,by decide⟩ = (⟨144957319,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10971,by decide⟩ = (⟨61155377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10971_0_0j0
  · exact n10971_0_0j1
  · exact n10971_0_0j2
  · exact n10971_0_0j3
  · exact n10971_0_0j4
  · exact n10971_0_0j5
  · exact n10971_0_0j6
  · exact n10971_0_0j7
  · exact n10971_0_0j8
  · exact n10971_0_0j9
  · exact n10971_0_0j10
private theorem n10972_0_0j0 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t0
private theorem n10972_0_0j1 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t1
private theorem n10972_0_0j2 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t2
private theorem n10972_0_0j3 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t3
private theorem n10972_0_0j5 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t5
private theorem n10972_0_0j6 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10972_0_0v (fun _ => activeSpan138) n10972_0_0t6
private theorem n10972_0_0j7 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t7
private theorem n10972_0_0j8 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t8
private theorem n10972_0_0j9 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10972_0_0v (by simp) n10972_0_0t9
private theorem n10972_0_0j4 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion151.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10972_valid endpointValue10973_valid endpointPass10972_4
private theorem n10972_0_0j10 : SpanFeatureComponent (atomOwner ⟨10972,by decide⟩) 138 (⟨61155377,88473600,by decide,by decide⟩ : ℚ) (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion399.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10972_valid endpointValue10973_valid endpointPass10972_10
theorem atomReplay10972 : Numerics.SpanFeatureBounds (atomOwner ⟨10972,by decide⟩) (atomSpan ⟨10972,by decide⟩) (atomLeft ⟨10972,by decide⟩) (atomRight ⟨10972,by decide⟩) := by
  have hs : atomSpan ⟨10972,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10972,by decide⟩ = (⟨61155377,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10972,by decide⟩ = (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10972_0_0j0
  · exact n10972_0_0j1
  · exact n10972_0_0j2
  · exact n10972_0_0j3
  · exact n10972_0_0j4
  · exact n10972_0_0j5
  · exact n10972_0_0j6
  · exact n10972_0_0j7
  · exact n10972_0_0j8
  · exact n10972_0_0j9
  · exact n10972_0_0j10
private theorem n10973_0_0j0 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t0
private theorem n10973_0_0j1 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t1
private theorem n10973_0_0j2 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t2
private theorem n10973_0_0j3 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t3
private theorem n10973_0_0j4 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t4
private theorem n10973_0_0j5 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t5
private theorem n10973_0_0j6 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10973_0_0v (fun _ => activeSpan138) n10973_0_0t6
private theorem n10973_0_0j7 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t7
private theorem n10973_0_0j8 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t8
private theorem n10973_0_0j9 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_0_0v (by simp) n10973_0_0t9
private theorem n10973_1_0j10 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨31312717309,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_1_0v (by simp) n10973_1_0t10
private theorem n10973_1_1j10 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨31312717309,45298483200,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10973_1_1v (by simp) n10973_1_1t10
private theorem n10973_0_0j10 : SpanFeatureComponent (atomOwner ⟨10973,by decide⟩) 138 (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) (⟨18121011,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n10973_1_0j10 n10973_1_1j10
theorem atomReplay10973 : Numerics.SpanFeatureBounds (atomOwner ⟨10973,by decide⟩) (atomSpan ⟨10973,by decide⟩) (atomLeft ⟨10973,by decide⟩) (atomRight ⟨10973,by decide⟩) := by
  have hs : atomSpan ⟨10973,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10973,by decide⟩ = (⟨3914041051,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10973,by decide⟩ = (⟨18121011,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10973_0_0j0
  · exact n10973_0_0j1
  · exact n10973_0_0j2
  · exact n10973_0_0j3
  · exact n10973_0_0j4
  · exact n10973_0_0j5
  · exact n10973_0_0j6
  · exact n10973_0_0j7
  · exact n10973_0_0j8
  · exact n10973_0_0j9
  · exact n10973_0_0j10
private theorem n10974_0_0j0 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t0
private theorem n10974_0_0j1 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t1
private theorem n10974_0_0j2 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t2
private theorem n10974_0_0j3 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t3
private theorem n10974_0_0j5 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t5
private theorem n10974_0_0j6 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10974_0_0v (fun _ => activeSpan138) n10974_0_0t6
private theorem n10974_0_0j7 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t7
private theorem n10974_0_0j8 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t8
private theorem n10974_0_0j9 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10974_0_0v (by simp) n10974_0_0t9
private theorem n10974_0_0j4 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10974_valid endpointValue10975_valid endpointPass10974_4
private theorem n10974_0_0j10 : SpanFeatureComponent (atomOwner ⟨10974,by decide⟩) 138 (⟨18121011,26214400,by decide,by decide⟩ : ℚ) (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10974_valid endpointValue10975_valid endpointPass10974_10
theorem atomReplay10974 : Numerics.SpanFeatureBounds (atomOwner ⟨10974,by decide⟩) (atomSpan ⟨10974,by decide⟩) (atomLeft ⟨10974,by decide⟩) (atomRight ⟨10974,by decide⟩) := by
  have hs : atomSpan ⟨10974,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10974,by decide⟩ = (⟨18121011,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10974,by decide⟩ = (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10974_0_0j0
  · exact n10974_0_0j1
  · exact n10974_0_0j2
  · exact n10974_0_0j3
  · exact n10974_0_0j4
  · exact n10974_0_0j5
  · exact n10974_0_0j6
  · exact n10974_0_0j7
  · exact n10974_0_0j8
  · exact n10974_0_0j9
  · exact n10974_0_0j10
private theorem n10975_0_0j0 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t0
private theorem n10975_0_0j1 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t1
private theorem n10975_0_0j2 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t2
private theorem n10975_0_0j3 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t3
private theorem n10975_0_0j5 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t5
private theorem n10975_0_0j6 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10975_0_0v (fun _ => activeSpan138) n10975_0_0t6
private theorem n10975_0_0j7 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t7
private theorem n10975_0_0j8 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t8
private theorem n10975_0_0j9 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10975_0_0v (by simp) n10975_0_0t9
private theorem n10975_0_0j4 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10975_valid endpointValue10976_valid endpointPass10975_4
private theorem n10975_0_0j10 : SpanFeatureComponent (atomOwner ⟨10975,by decide⟩) 138 (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) (⟨3733,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10975_valid endpointValue10976_valid endpointPass10975_10
theorem atomReplay10975 : Numerics.SpanFeatureBounds (atomOwner ⟨10975,by decide⟩) (atomSpan ⟨10975,by decide⟩) (atomLeft ⟨10975,by decide⟩) (atomRight ⟨10975,by decide⟩) := by
  have hs : atomSpan ⟨10975,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10975,by decide⟩ = (⟨3914236097,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10975,by decide⟩ = (⟨3733,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10975_0_0j0
  · exact n10975_0_0j1
  · exact n10975_0_0j2
  · exact n10975_0_0j3
  · exact n10975_0_0j4
  · exact n10975_0_0j5
  · exact n10975_0_0j6
  · exact n10975_0_0j7
  · exact n10975_0_0j8
  · exact n10975_0_0j9
  · exact n10975_0_0j10

theorem replayPart342 : CoversIndices AtomReplayed 10944 10976 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10944 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10944
  · intro h
    exact atomReplay10945
  · intro h
    exact atomReplay10946
  · intro h
    exact atomReplay10947
  · intro h
    exact atomReplay10948
  · intro h
    exact atomReplay10949
  · intro h
    exact atomReplay10950
  · intro h
    exact atomReplay10951
  · intro h
    exact atomReplay10952
  · intro h
    exact atomReplay10953
  · intro h
    exact atomReplay10954
  · intro h
    exact atomReplay10955
  · intro h
    exact atomReplay10956
  · intro h
    exact atomReplay10957
  · intro h
    exact atomReplay10958
  · intro h
    exact atomReplay10959
  · intro h
    exact atomReplay10960
  · intro h
    exact atomReplay10961
  · intro h
    exact atomReplay10962
  · intro h
    exact atomReplay10963
  · intro h
    exact atomReplay10964
  · intro h
    exact atomReplay10965
  · intro h
    exact atomReplay10966
  · intro h
    exact atomReplay10967
  · intro h
    exact atomReplay10968
  · intro h
    exact atomReplay10969
  · intro h
    exact atomReplay10970
  · intro h
    exact atomReplay10971
  · intro h
    exact atomReplay10972
  · intro h
    exact atomReplay10973
  · intro h
    exact atomReplay10974
  · intro h
    exact atomReplay10975
end Frankl.CertificateFeature
