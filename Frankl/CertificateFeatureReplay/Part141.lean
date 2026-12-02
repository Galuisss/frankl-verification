import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part141
import Frankl.CertificateFeatureReplay.Part139
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4512_0_0j0 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t0
private theorem n4512_0_0j1 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t1
private theorem n4512_0_0j2 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t2
private theorem n4512_0_0j3 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t3
private theorem n4512_0_0j5 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t5
private theorem n4512_0_0j6 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4512_0_0v (fun _ => activeSpan127) n4512_0_0t6
private theorem n4512_0_0j7 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t7
private theorem n4512_0_0j8 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t8
private theorem n4512_0_0j9 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4512_0_0v (by simp) n4512_0_0t9
private theorem n4512_0_0j4 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4512_valid endpointValue4513_valid endpointPass4512_4
private theorem n4512_0_0j10 : SpanFeatureComponent (atomOwner ⟨4512,by decide⟩) 127 (⟨133559603,209715200,by decide,by decide⟩ : ℚ) (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4512_valid endpointValue4513_valid endpointPass4512_10
theorem atomReplay4512 : Numerics.SpanFeatureBounds (atomOwner ⟨4512,by decide⟩) (atomSpan ⟨4512,by decide⟩) (atomLeft ⟨4512,by decide⟩) (atomRight ⟨4512,by decide⟩) := by
  have hs : atomSpan ⟨4512,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4512,by decide⟩ = (⟨133559603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4512,by decide⟩ = (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4512_0_0j0
  · exact n4512_0_0j1
  · exact n4512_0_0j2
  · exact n4512_0_0j3
  · exact n4512_0_0j4
  · exact n4512_0_0j5
  · exact n4512_0_0j6
  · exact n4512_0_0j7
  · exact n4512_0_0j8
  · exact n4512_0_0j9
  · exact n4512_0_0j10
private theorem n4513_0_0j0 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t0
private theorem n4513_0_0j1 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t1
private theorem n4513_0_0j2 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t2
private theorem n4513_0_0j3 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t3
private theorem n4513_0_0j5 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t5
private theorem n4513_0_0j6 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4513_0_0v (fun _ => activeSpan127) n4513_0_0t6
private theorem n4513_0_0j7 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t7
private theorem n4513_0_0j8 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t8
private theorem n4513_0_0j9 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4513_0_0v (by simp) n4513_0_0t9
private theorem n4513_0_0j4 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4513_valid endpointValue4514_valid endpointPass4513_4
private theorem n4513_0_0j10 : SpanFeatureComponent (atomOwner ⟨4513,by decide⟩) 127 (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) (⟨110053,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4513_valid endpointValue4514_valid endpointPass4513_10
theorem atomReplay4513 : Numerics.SpanFeatureBounds (atomOwner ⟨4513,by decide⟩) (atomSpan ⟨4513,by decide⟩) (atomLeft ⟨4513,by decide⟩) (atomRight ⟨4513,by decide⟩) := by
  have hs : atomSpan ⟨4513,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4513,by decide⟩ = (⟨5769860749,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4513,by decide⟩ = (⟨110053,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4513_0_0j0
  · exact n4513_0_0j1
  · exact n4513_0_0j2
  · exact n4513_0_0j3
  · exact n4513_0_0j4
  · exact n4513_0_0j5
  · exact n4513_0_0j6
  · exact n4513_0_0j7
  · exact n4513_0_0j8
  · exact n4513_0_0j9
  · exact n4513_0_0j10
private theorem n4514_0_0j0 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t0
private theorem n4514_0_0j1 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t1
private theorem n4514_0_0j2 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t2
private theorem n4514_0_0j3 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t3
private theorem n4514_0_0j5 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t5
private theorem n4514_0_0j6 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4514_0_0v (fun _ => activeSpan127) n4514_0_0t6
private theorem n4514_0_0j7 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t7
private theorem n4514_0_0j8 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t8
private theorem n4514_0_0j9 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4514_0_0v (by simp) n4514_0_0t9
private theorem n4514_0_0j4 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4514_valid endpointValue4515_valid endpointPass4514_4
private theorem n4514_0_0j10 : SpanFeatureComponent (atomOwner ⟨4514,by decide⟩) 127 (⟨110053,172800,by decide,by decide⟩ : ℚ) (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4514_valid endpointValue4515_valid endpointPass4514_10
theorem atomReplay4514 : Numerics.SpanFeatureBounds (atomOwner ⟨4514,by decide⟩) (atomSpan ⟨4514,by decide⟩) (atomLeft ⟨4514,by decide⟩) (atomRight ⟨4514,by decide⟩) := by
  have hs : atomSpan ⟨4514,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4514,by decide⟩ = (⟨110053,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4514,by decide⟩ = (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4514_0_0j0
  · exact n4514_0_0j1
  · exact n4514_0_0j2
  · exact n4514_0_0j3
  · exact n4514_0_0j4
  · exact n4514_0_0j5
  · exact n4514_0_0j6
  · exact n4514_0_0j7
  · exact n4514_0_0j8
  · exact n4514_0_0j9
  · exact n4514_0_0j10
private theorem n4515_0_0j0 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t0
private theorem n4515_0_0j1 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t1
private theorem n4515_0_0j2 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t2
private theorem n4515_0_0j3 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t3
private theorem n4515_0_0j5 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t5
private theorem n4515_0_0j6 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4515_0_0v (fun _ => activeSpan127) n4515_0_0t6
private theorem n4515_0_0j7 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t7
private theorem n4515_0_0j8 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t8
private theorem n4515_0_0j9 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4515_0_0v (by simp) n4515_0_0t9
private theorem n4515_0_0j4 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4515_valid endpointValue4516_valid endpointPass4515_4
private theorem n4515_0_0j10 : SpanFeatureComponent (atomOwner ⟨4515,by decide⟩) 127 (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4515_valid endpointValue4516_valid endpointPass4515_10
theorem atomReplay4515 : Numerics.SpanFeatureBounds (atomOwner ⟨4515,by decide⟩) (atomSpan ⟨4515,by decide⟩) (atomLeft ⟨4515,by decide⟩) (atomRight ⟨4515,by decide⟩) := by
  have hs : atomSpan ⟨4515,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4515,by decide⟩ = (⟨1068524589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4515,by decide⟩ = (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4515_0_0j0
  · exact n4515_0_0j1
  · exact n4515_0_0j2
  · exact n4515_0_0j3
  · exact n4515_0_0j4
  · exact n4515_0_0j5
  · exact n4515_0_0j6
  · exact n4515_0_0j7
  · exact n4515_0_0j8
  · exact n4515_0_0j9
  · exact n4515_0_0j10
private theorem n4516_0_0j0 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t0
private theorem n4516_0_0j1 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t1
private theorem n4516_0_0j2 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t2
private theorem n4516_0_0j3 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t3
private theorem n4516_0_0j5 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t5
private theorem n4516_0_0j6 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4516_0_0v (fun _ => activeSpan127) n4516_0_0t6
private theorem n4516_0_0j7 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t7
private theorem n4516_0_0j8 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t8
private theorem n4516_0_0j9 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4516_0_0v (by simp) n4516_0_0t9
private theorem n4516_0_0j4 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4516_valid endpointValue4517_valid endpointPass4516_4
private theorem n4516_0_0j10 : SpanFeatureComponent (atomOwner ⟨4516,by decide⟩) 127 (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4516_valid endpointValue4517_valid endpointPass4516_10
theorem atomReplay4516 : Numerics.SpanFeatureBounds (atomOwner ⟨4516,by decide⟩) (atomSpan ⟨4516,by decide⟩) (atomLeft ⟨4516,by decide⟩) (atomRight ⟨4516,by decide⟩) := by
  have hs : atomSpan ⟨4516,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4516,by decide⟩ = (⟨3606324319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4516,by decide⟩ = (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4516_0_0j0
  · exact n4516_0_0j1
  · exact n4516_0_0j2
  · exact n4516_0_0j3
  · exact n4516_0_0j4
  · exact n4516_0_0j5
  · exact n4516_0_0j6
  · exact n4516_0_0j7
  · exact n4516_0_0j8
  · exact n4516_0_0j9
  · exact n4516_0_0j10
private theorem n4517_0_0j0 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t0
private theorem n4517_0_0j1 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t1
private theorem n4517_0_0j2 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t2
private theorem n4517_0_0j3 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t3
private theorem n4517_0_0j5 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t5
private theorem n4517_0_0j6 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4517_0_0v (fun _ => activeSpan127) n4517_0_0t6
private theorem n4517_0_0j7 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t7
private theorem n4517_0_0j8 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t8
private theorem n4517_0_0j9 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4517_0_0v (by simp) n4517_0_0t9
private theorem n4517_0_0j4 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4517_valid endpointValue4518_valid endpointPass4517_4
private theorem n4517_0_0j10 : SpanFeatureComponent (atomOwner ⟨4517,by decide⟩) 127 (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) (⟨3339289,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4517_valid endpointValue4518_valid endpointPass4517_10
theorem atomReplay4517 : Numerics.SpanFeatureBounds (atomOwner ⟨4517,by decide⟩) (atomSpan ⟨4517,by decide⟩) (atomLeft ⟨4517,by decide⟩) (atomRight ⟨4517,by decide⟩) := by
  have hs : atomSpan ⟨4517,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4517,by decide⟩ = (⟨28851025573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4517,by decide⟩ = (⟨3339289,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4517_0_0j0
  · exact n4517_0_0j1
  · exact n4517_0_0j2
  · exact n4517_0_0j3
  · exact n4517_0_0j4
  · exact n4517_0_0j5
  · exact n4517_0_0j6
  · exact n4517_0_0j7
  · exact n4517_0_0j8
  · exact n4517_0_0j9
  · exact n4517_0_0j10
private theorem n4518_0_0j0 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t0
private theorem n4518_0_0j1 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t1
private theorem n4518_0_0j2 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t2
private theorem n4518_0_0j3 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t3
private theorem n4518_0_0j5 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t5
private theorem n4518_0_0j6 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4518_0_0v (fun _ => activeSpan127) n4518_0_0t6
private theorem n4518_0_0j7 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t7
private theorem n4518_0_0j8 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t8
private theorem n4518_0_0j9 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4518_0_0v (by simp) n4518_0_0t9
private theorem n4518_0_0j4 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4518_valid endpointValue4519_valid endpointPass4518_4
private theorem n4518_0_0j10 : SpanFeatureComponent (atomOwner ⟨4518,by decide⟩) 127 (⟨3339289,5242880,by decide,by decide⟩ : ℚ) (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4518_valid endpointValue4519_valid endpointPass4518_10
theorem atomReplay4518 : Numerics.SpanFeatureBounds (atomOwner ⟨4518,by decide⟩) (atomSpan ⟨4518,by decide⟩) (atomLeft ⟨4518,by decide⟩) (atomRight ⟨4518,by decide⟩) := by
  have hs : atomSpan ⟨4518,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4518,by decide⟩ = (⟨3339289,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4518,by decide⟩ = (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4518_0_0j0
  · exact n4518_0_0j1
  · exact n4518_0_0j2
  · exact n4518_0_0j3
  · exact n4518_0_0j4
  · exact n4518_0_0j5
  · exact n4518_0_0j6
  · exact n4518_0_0j7
  · exact n4518_0_0j8
  · exact n4518_0_0j9
  · exact n4518_0_0j10
private theorem n4519_0_0j0 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t0
private theorem n4519_0_0j1 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t1
private theorem n4519_0_0j2 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t2
private theorem n4519_0_0j3 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t3
private theorem n4519_0_0j5 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t5
private theorem n4519_0_0j6 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4519_0_0v (fun _ => activeSpan127) n4519_0_0t6
private theorem n4519_0_0j7 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t7
private theorem n4519_0_0j8 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t8
private theorem n4519_0_0j9 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4519_0_0v (by simp) n4519_0_0t9
private theorem n4519_0_0j4 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4519_valid endpointValue4520_valid endpointPass4519_4
private theorem n4519_0_0j10 : SpanFeatureComponent (atomOwner ⟨4519,by decide⟩) 127 (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4519_valid endpointValue4520_valid endpointPass4519_10
theorem atomReplay4519 : Numerics.SpanFeatureBounds (atomOwner ⟨4519,by decide⟩) (atomSpan ⟨4519,by decide⟩) (atomLeft ⟨4519,by decide⟩) (atomRight ⟨4519,by decide⟩) := by
  have hs : atomSpan ⟨4519,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4519,by decide⟩ = (⟨28851888707,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4519,by decide⟩ = (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4519_0_0j0
  · exact n4519_0_0j1
  · exact n4519_0_0j2
  · exact n4519_0_0j3
  · exact n4519_0_0j4
  · exact n4519_0_0j5
  · exact n4519_0_0j6
  · exact n4519_0_0j7
  · exact n4519_0_0j8
  · exact n4519_0_0j9
  · exact n4519_0_0j10
private theorem n4520_0_0j0 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t0
private theorem n4520_0_0j1 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t1
private theorem n4520_0_0j2 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t2
private theorem n4520_0_0j3 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t3
private theorem n4520_0_0j5 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t5
private theorem n4520_0_0j6 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4520_0_0v (fun _ => activeSpan127) n4520_0_0t6
private theorem n4520_0_0j7 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t7
private theorem n4520_0_0j8 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t8
private theorem n4520_0_0j9 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4520_0_0v (by simp) n4520_0_0t9
private theorem n4520_0_0j4 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4520_valid endpointValue4521_valid endpointPass4520_4
private theorem n4520_0_0j10 : SpanFeatureComponent (atomOwner ⟨4520,by decide⟩) 127 (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4520_valid endpointValue4521_valid endpointPass4520_10
theorem atomReplay4520 : Numerics.SpanFeatureBounds (atomOwner ⟨4520,by decide⟩) (atomSpan ⟨4520,by decide⟩) (atomLeft ⟨4520,by decide⟩) (atomRight ⟨4520,by decide⟩) := by
  have hs : atomSpan ⟨4520,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4520,by decide⟩ = (⟨3606540101,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4520,by decide⟩ = (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4520_0_0j0
  · exact n4520_0_0j1
  · exact n4520_0_0j2
  · exact n4520_0_0j3
  · exact n4520_0_0j4
  · exact n4520_0_0j5
  · exact n4520_0_0j6
  · exact n4520_0_0j7
  · exact n4520_0_0j8
  · exact n4520_0_0j9
  · exact n4520_0_0j10
private theorem n4521_0_0j0 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t0
private theorem n4521_0_0j1 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t1
private theorem n4521_0_0j2 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t2
private theorem n4521_0_0j3 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t3
private theorem n4521_0_0j5 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t5
private theorem n4521_0_0j6 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4521_0_0v (fun _ => activeSpan127) n4521_0_0t6
private theorem n4521_0_0j7 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t7
private theorem n4521_0_0j8 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t8
private theorem n4521_0_0j9 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4521_0_0v (by simp) n4521_0_0t9
private theorem n4521_0_0j4 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4521_valid endpointValue4522_valid endpointPass4521_4
private theorem n4521_0_0j10 : SpanFeatureComponent (atomOwner ⟨4521,by decide⟩) 127 (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) (⟨56353879,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4521_valid endpointValue4522_valid endpointPass4521_10
theorem atomReplay4521 : Numerics.SpanFeatureBounds (atomOwner ⟨4521,by decide⟩) (atomSpan ⟨4521,by decide⟩) (atomLeft ⟨4521,by decide⟩) (atomRight ⟨4521,by decide⟩) := by
  have hs : atomSpan ⟨4521,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4521,by decide⟩ = (⟨1068620491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4521,by decide⟩ = (⟨56353879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4521_0_0j0
  · exact n4521_0_0j1
  · exact n4521_0_0j2
  · exact n4521_0_0j3
  · exact n4521_0_0j4
  · exact n4521_0_0j5
  · exact n4521_0_0j6
  · exact n4521_0_0j7
  · exact n4521_0_0j8
  · exact n4521_0_0j9
  · exact n4521_0_0j10
private theorem n4522_0_0j0 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t0
private theorem n4522_0_0j1 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t1
private theorem n4522_0_0j2 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t2
private theorem n4522_0_0j3 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t3
private theorem n4522_0_0j5 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t5
private theorem n4522_0_0j6 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4522_0_0v (fun _ => activeSpan127) n4522_0_0t6
private theorem n4522_0_0j7 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t7
private theorem n4522_0_0j8 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t8
private theorem n4522_0_0j9 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4522_0_0v (by simp) n4522_0_0t9
private theorem n4522_0_0j4 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4522_valid endpointValue4523_valid endpointPass4522_4
private theorem n4522_0_0j10 : SpanFeatureComponent (atomOwner ⟨4522,by decide⟩) 127 (⟨56353879,88473600,by decide,by decide⟩ : ℚ) (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4522_valid endpointValue4523_valid endpointPass4522_10
theorem atomReplay4522 : Numerics.SpanFeatureBounds (atomOwner ⟨4522,by decide⟩) (atomSpan ⟨4522,by decide⟩) (atomLeft ⟨4522,by decide⟩) (atomRight ⟨4522,by decide⟩) := by
  have hs : atomSpan ⟨4522,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4522,by decide⟩ = (⟨56353879,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4522,by decide⟩ = (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4522_0_0j0
  · exact n4522_0_0j1
  · exact n4522_0_0j2
  · exact n4522_0_0j3
  · exact n4522_0_0j4
  · exact n4522_0_0j5
  · exact n4522_0_0j6
  · exact n4522_0_0j7
  · exact n4522_0_0j8
  · exact n4522_0_0j9
  · exact n4522_0_0j10
private theorem n4523_0_0j0 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t0
private theorem n4523_0_0j1 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t1
private theorem n4523_0_0j2 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t2
private theorem n4523_0_0j3 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t3
private theorem n4523_0_0j5 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t5
private theorem n4523_0_0j6 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4523_0_0v (fun _ => activeSpan127) n4523_0_0t6
private theorem n4523_0_0j7 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t7
private theorem n4523_0_0j8 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t8
private theorem n4523_0_0j9 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4523_0_0v (by simp) n4523_0_0t9
private theorem n4523_0_0j4 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4523_valid endpointValue4524_valid endpointPass4523_4
private theorem n4523_0_0j10 : SpanFeatureComponent (atomOwner ⟨4523,by decide⟩) 127 (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) (⟨133583577,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4523_valid endpointValue4524_valid endpointPass4523_10
theorem atomReplay4523 : Numerics.SpanFeatureBounds (atomOwner ⟨4523,by decide⟩) (atomSpan ⟨4523,by decide⟩) (atomLeft ⟨4523,by decide⟩) (atomRight ⟨4523,by decide⟩) := by
  have hs : atomSpan ⟨4523,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4523,by decide⟩ = (⟨1154144767,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4523,by decide⟩ = (⟨133583577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4523_0_0j0
  · exact n4523_0_0j1
  · exact n4523_0_0j2
  · exact n4523_0_0j3
  · exact n4523_0_0j4
  · exact n4523_0_0j5
  · exact n4523_0_0j6
  · exact n4523_0_0j7
  · exact n4523_0_0j8
  · exact n4523_0_0j9
  · exact n4523_0_0j10
private theorem n4524_0_0j0 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t0
private theorem n4524_0_0j1 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t1
private theorem n4524_0_0j2 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t2
private theorem n4524_0_0j3 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t3
private theorem n4524_0_0j5 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t5
private theorem n4524_0_0j6 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4524_0_0v (fun _ => activeSpan127) n4524_0_0t6
private theorem n4524_0_0j7 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t7
private theorem n4524_0_0j8 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t8
private theorem n4524_0_0j9 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4524_0_0v (by simp) n4524_0_0t9
private theorem n4524_0_0j4 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4524_valid endpointValue4525_valid endpointPass4524_4
private theorem n4524_0_0j10 : SpanFeatureComponent (atomOwner ⟨4524,by decide⟩) 127 (⟨133583577,209715200,by decide,by decide⟩ : ℚ) (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4524_valid endpointValue4525_valid endpointPass4524_10
theorem atomReplay4524 : Numerics.SpanFeatureBounds (atomOwner ⟨4524,by decide⟩) (atomSpan ⟨4524,by decide⟩) (atomLeft ⟨4524,by decide⟩) (atomRight ⟨4524,by decide⟩) := by
  have hs : atomSpan ⟨4524,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4524,by decide⟩ = (⟨133583577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4524,by decide⟩ = (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4524_0_0j0
  · exact n4524_0_0j1
  · exact n4524_0_0j2
  · exact n4524_0_0j3
  · exact n4524_0_0j4
  · exact n4524_0_0j5
  · exact n4524_0_0j6
  · exact n4524_0_0j7
  · exact n4524_0_0j8
  · exact n4524_0_0j9
  · exact n4524_0_0j10
private theorem n4525_0_0j0 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t0
private theorem n4525_0_0j1 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t1
private theorem n4525_0_0j2 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t2
private theorem n4525_0_0j3 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t3
private theorem n4525_0_0j5 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t5
private theorem n4525_0_0j6 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4525_0_0v (fun _ => activeSpan127) n4525_0_0t6
private theorem n4525_0_0j7 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t7
private theorem n4525_0_0j8 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t8
private theorem n4525_0_0j9 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4525_0_0v (by simp) n4525_0_0t9
private theorem n4525_0_0j4 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4525_valid endpointValue4526_valid endpointPass4525_4
private theorem n4525_0_0j10 : SpanFeatureComponent (atomOwner ⟨4525,by decide⟩) 127 (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) (⟨450858133,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4525_valid endpointValue4526_valid endpointPass4525_10
theorem atomReplay4525 : Numerics.SpanFeatureBounds (atomOwner ⟨4525,by decide⟩) (atomSpan ⟨4525,by decide⟩) (atomLeft ⟨4525,by decide⟩) (atomRight ⟨4525,by decide⟩) := by
  have hs : atomSpan ⟨4525,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4525,by decide⟩ = (⟨28854486413,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4525,by decide⟩ = (⟨450858133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4525_0_0j0
  · exact n4525_0_0j1
  · exact n4525_0_0j2
  · exact n4525_0_0j3
  · exact n4525_0_0j4
  · exact n4525_0_0j5
  · exact n4525_0_0j6
  · exact n4525_0_0j7
  · exact n4525_0_0j8
  · exact n4525_0_0j9
  · exact n4525_0_0j10
private theorem n4526_0_0j0 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t0
private theorem n4526_0_0j1 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t1
private theorem n4526_0_0j2 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t2
private theorem n4526_0_0j3 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t3
private theorem n4526_0_0j5 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t5
private theorem n4526_0_0j6 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4526_0_0v (fun _ => activeSpan127) n4526_0_0t6
private theorem n4526_0_0j7 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t7
private theorem n4526_0_0j8 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t8
private theorem n4526_0_0j9 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4526_0_0v (by simp) n4526_0_0t9
private theorem n4526_0_0j4 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4526_valid endpointValue4527_valid endpointPass4526_4
private theorem n4526_0_0j10 : SpanFeatureComponent (atomOwner ⟨4526,by decide⟩) 127 (⟨450858133,707788800,by decide,by decide⟩ : ℚ) (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4526_valid endpointValue4527_valid endpointPass4526_10
theorem atomReplay4526 : Numerics.SpanFeatureBounds (atomOwner ⟨4526,by decide⟩) (atomSpan ⟨4526,by decide⟩) (atomLeft ⟨4526,by decide⟩) (atomRight ⟨4526,by decide⟩) := by
  have hs : atomSpan ⟨4526,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4526,by decide⟩ = (⟨450858133,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4526,by decide⟩ = (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4526_0_0j0
  · exact n4526_0_0j1
  · exact n4526_0_0j2
  · exact n4526_0_0j3
  · exact n4526_0_0j4
  · exact n4526_0_0j5
  · exact n4526_0_0j6
  · exact n4526_0_0j7
  · exact n4526_0_0j8
  · exact n4526_0_0j9
  · exact n4526_0_0j10
private theorem n4527_0_0j0 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t0
private theorem n4527_0_0j1 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t1
private theorem n4527_0_0j2 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t2
private theorem n4527_0_0j3 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t3
private theorem n4527_0_0j5 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t5
private theorem n4527_0_0j6 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4527_0_0v (fun _ => activeSpan127) n4527_0_0t6
private theorem n4527_0_0j7 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t7
private theorem n4527_0_0j8 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t8
private theorem n4527_0_0j9 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4527_0_0v (by simp) n4527_0_0t9
private theorem n4527_0_0j4 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4527_valid endpointValue4528_valid endpointPass4527_4
private theorem n4527_0_0j10 : SpanFeatureComponent (atomOwner ⟨4527,by decide⟩) 127 (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4527_valid endpointValue4528_valid endpointPass4527_10
theorem atomReplay4527 : Numerics.SpanFeatureBounds (atomOwner ⟨4527,by decide⟩) (atomSpan ⟨4527,by decide⟩) (atomLeft ⟨4527,by decide⟩) (atomRight ⟨4527,by decide⟩) := by
  have hs : atomSpan ⟨4527,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4527,by decide⟩ = (⟨1068716849,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4527,by decide⟩ = (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4527_0_0j0
  · exact n4527_0_0j1
  · exact n4527_0_0j2
  · exact n4527_0_0j3
  · exact n4527_0_0j4
  · exact n4527_0_0j5
  · exact n4527_0_0j6
  · exact n4527_0_0j7
  · exact n4527_0_0j8
  · exact n4527_0_0j9
  · exact n4527_0_0j10
private theorem n4528_0_0j0 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t0
private theorem n4528_0_0j1 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t1
private theorem n4528_0_0j2 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t2
private theorem n4528_0_0j3 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t3
private theorem n4528_0_0j5 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t5
private theorem n4528_0_0j6 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4528_0_0v (fun _ => activeSpan127) n4528_0_0t6
private theorem n4528_0_0j7 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t7
private theorem n4528_0_0j8 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t8
private theorem n4528_0_0j9 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4528_0_0v (by simp) n4528_0_0t9
private theorem n4528_0_0j4 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4528_valid endpointValue4529_valid endpointPass4528_4
private theorem n4528_0_0j10 : SpanFeatureComponent (atomOwner ⟨4528,by decide⟩) 127 (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4528_valid endpointValue4529_valid endpointPass4528_10
theorem atomReplay4528 : Numerics.SpanFeatureBounds (atomOwner ⟨4528,by decide⟩) (atomSpan ⟨4528,by decide⟩) (atomLeft ⟨4528,by decide⟩) (atomRight ⟨4528,by decide⟩) := by
  have hs : atomSpan ⟨4528,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4528,by decide⟩ = (⟨721394741,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4528,by decide⟩ = (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4528_0_0j0
  · exact n4528_0_0j1
  · exact n4528_0_0j2
  · exact n4528_0_0j3
  · exact n4528_0_0j4
  · exact n4528_0_0j5
  · exact n4528_0_0j6
  · exact n4528_0_0j7
  · exact n4528_0_0j8
  · exact n4528_0_0j9
  · exact n4528_0_0j10
private theorem n4529_0_0j0 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t0
private theorem n4529_0_0j1 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t1
private theorem n4529_0_0j2 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t2
private theorem n4529_0_0j3 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t3
private theorem n4529_0_0j5 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t5
private theorem n4529_0_0j6 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4529_0_0v (fun _ => activeSpan127) n4529_0_0t6
private theorem n4529_0_0j7 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t7
private theorem n4529_0_0j8 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t8
private theorem n4529_0_0j9 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4529_0_0v (by simp) n4529_0_0t9
private theorem n4529_0_0j4 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4529_valid endpointValue4530_valid endpointPass4529_4
private theorem n4529_0_0j10 : SpanFeatureComponent (atomOwner ⟨4529,by decide⟩) 127 (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) (⟨260929,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4529_valid endpointValue4530_valid endpointPass4529_10
theorem atomReplay4529 : Numerics.SpanFeatureBounds (atomOwner ⟨4529,by decide⟩) (atomSpan ⟨4529,by decide⟩) (atomLeft ⟨4529,by decide⟩) (atomRight ⟨4529,by decide⟩) := by
  have hs : atomSpan ⟨4529,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4529,by decide⟩ = (⟨28856224657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4529,by decide⟩ = (⟨260929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4529_0_0j0
  · exact n4529_0_0j1
  · exact n4529_0_0j2
  · exact n4529_0_0j3
  · exact n4529_0_0j4
  · exact n4529_0_0j5
  · exact n4529_0_0j6
  · exact n4529_0_0j7
  · exact n4529_0_0j8
  · exact n4529_0_0j9
  · exact n4529_0_0j10
private theorem n4530_0_0j0 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t0
private theorem n4530_0_0j1 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t1
private theorem n4530_0_0j2 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t2
private theorem n4530_0_0j3 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t3
private theorem n4530_0_0j5 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t5
private theorem n4530_0_0j6 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4530_0_0v (fun _ => activeSpan127) n4530_0_0t6
private theorem n4530_0_0j7 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t7
private theorem n4530_0_0j8 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t8
private theorem n4530_0_0j9 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4530_0_0v (by simp) n4530_0_0t9
private theorem n4530_0_0j4 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4530_valid endpointValue4531_valid endpointPass4530_4
private theorem n4530_0_0j10 : SpanFeatureComponent (atomOwner ⟨4530,by decide⟩) 127 (⟨260929,409600,by decide,by decide⟩ : ℚ) (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4530_valid endpointValue4531_valid endpointPass4530_10
theorem atomReplay4530 : Numerics.SpanFeatureBounds (atomOwner ⟨4530,by decide⟩) (atomSpan ⟨4530,by decide⟩) (atomLeft ⟨4530,by decide⟩) (atomRight ⟨4530,by decide⟩) := by
  have hs : atomSpan ⟨4530,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4530,by decide⟩ = (⟨260929,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4530,by decide⟩ = (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4530_0_0j0
  · exact n4530_0_0j1
  · exact n4530_0_0j2
  · exact n4530_0_0j3
  · exact n4530_0_0j4
  · exact n4530_0_0j5
  · exact n4530_0_0j6
  · exact n4530_0_0j7
  · exact n4530_0_0j8
  · exact n4530_0_0j9
  · exact n4530_0_0j10
private theorem n4531_0_0j0 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t0
private theorem n4531_0_0j1 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t1
private theorem n4531_0_0j2 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t2
private theorem n4531_0_0j3 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t3
private theorem n4531_0_0j5 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t5
private theorem n4531_0_0j6 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4531_0_0v (fun _ => activeSpan127) n4531_0_0t6
private theorem n4531_0_0j7 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t7
private theorem n4531_0_0j8 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t8
private theorem n4531_0_0j9 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4531_0_0v (by simp) n4531_0_0t9
private theorem n4531_0_0j4 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4531_valid endpointValue4532_valid endpointPass4531_4
private theorem n4531_0_0j10 : SpanFeatureComponent (atomOwner ⟨4531,by decide⟩) 127 (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4531_valid endpointValue4532_valid endpointPass4531_10
theorem atomReplay4531 : Numerics.SpanFeatureBounds (atomOwner ⟨4531,by decide⟩) (atomSpan ⟨4531,by decide⟩) (atomLeft ⟨4531,by decide⟩) (atomRight ⟨4531,by decide⟩) := by
  have hs : atomSpan ⟨4531,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4531,by decide⟩ = (⟨28857095567,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4531,by decide⟩ = (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4531_0_0j0
  · exact n4531_0_0j1
  · exact n4531_0_0j2
  · exact n4531_0_0j3
  · exact n4531_0_0j4
  · exact n4531_0_0j5
  · exact n4531_0_0j6
  · exact n4531_0_0j7
  · exact n4531_0_0j8
  · exact n4531_0_0j9
  · exact n4531_0_0j10
private theorem n4532_0_0j0 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t0
private theorem n4532_0_0j1 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t1
private theorem n4532_0_0j2 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t2
private theorem n4532_0_0j3 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t3
private theorem n4532_0_0j5 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t5
private theorem n4532_0_0j6 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4532_0_0v (fun _ => activeSpan127) n4532_0_0t6
private theorem n4532_0_0j7 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t7
private theorem n4532_0_0j8 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t8
private theorem n4532_0_0j9 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4532_0_0v (by simp) n4532_0_0t9
private theorem n4532_0_0j4 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4532_valid endpointValue4533_valid endpointPass4532_4
private theorem n4532_0_0j10 : SpanFeatureComponent (atomOwner ⟨4532,by decide⟩) 127 (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) (⟨213762723,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4532_valid endpointValue4533_valid endpointPass4532_10
theorem atomReplay4532 : Numerics.SpanFeatureBounds (atomOwner ⟨4532,by decide⟩) (atomSpan ⟨4532,by decide⟩) (atomLeft ⟨4532,by decide⟩) (atomRight ⟨4532,by decide⟩) := by
  have hs : atomSpan ⟨4532,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4532,by decide⟩ = (⟨3607191431,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4532,by decide⟩ = (⟨213762723,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4532_0_0j0
  · exact n4532_0_0j1
  · exact n4532_0_0j2
  · exact n4532_0_0j3
  · exact n4532_0_0j4
  · exact n4532_0_0j5
  · exact n4532_0_0j6
  · exact n4532_0_0j7
  · exact n4532_0_0j8
  · exact n4532_0_0j9
  · exact n4532_0_0j10
private theorem n4533_0_0j0 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t0
private theorem n4533_0_0j1 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t1
private theorem n4533_0_0j2 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t2
private theorem n4533_0_0j3 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t3
private theorem n4533_0_0j5 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t5
private theorem n4533_0_0j6 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4533_0_0v (fun _ => activeSpan127) n4533_0_0t6
private theorem n4533_0_0j7 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t7
private theorem n4533_0_0j8 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t8
private theorem n4533_0_0j9 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4533_0_0v (by simp) n4533_0_0t9
private theorem n4533_0_0j4 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4533_valid endpointValue4534_valid endpointPass4533_4
private theorem n4533_0_0j10 : SpanFeatureComponent (atomOwner ⟨4533,by decide⟩) 127 (⟨213762723,335544320,by decide,by decide⟩ : ℚ) (⟨450912563,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4533_valid endpointValue4534_valid endpointPass4533_10
theorem atomReplay4533 : Numerics.SpanFeatureBounds (atomOwner ⟨4533,by decide⟩) (atomSpan ⟨4533,by decide⟩) (atomLeft ⟨4533,by decide⟩) (atomRight ⟨4533,by decide⟩) := by
  have hs : atomSpan ⟨4533,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4533,by decide⟩ = (⟨213762723,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4533,by decide⟩ = (⟨450912563,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4533_0_0j0
  · exact n4533_0_0j1
  · exact n4533_0_0j2
  · exact n4533_0_0j3
  · exact n4533_0_0j4
  · exact n4533_0_0j5
  · exact n4533_0_0j6
  · exact n4533_0_0j7
  · exact n4533_0_0j8
  · exact n4533_0_0j9
  · exact n4533_0_0j10
private theorem n4534_0_0j0 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t0
private theorem n4534_0_0j1 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t1
private theorem n4534_0_0j2 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t2
private theorem n4534_0_0j3 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t3
private theorem n4534_0_0j5 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t5
private theorem n4534_0_0j6 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4534_0_0v (fun _ => activeSpan127) n4534_0_0t6
private theorem n4534_0_0j7 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t7
private theorem n4534_0_0j8 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t8
private theorem n4534_0_0j9 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4534_0_0v (by simp) n4534_0_0t9
private theorem n4534_0_0j4 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4534_valid endpointValue4535_valid endpointPass4534_4
private theorem n4534_0_0j10 : SpanFeatureComponent (atomOwner ⟨4534,by decide⟩) 127 (⟨450912563,707788800,by decide,by decide⟩ : ℚ) (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4534_valid endpointValue4535_valid endpointPass4534_10
theorem atomReplay4534 : Numerics.SpanFeatureBounds (atomOwner ⟨4534,by decide⟩) (atomSpan ⟨4534,by decide⟩) (atomLeft ⟨4534,by decide⟩) (atomRight ⟨4534,by decide⟩) := by
  have hs : atomSpan ⟨4534,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4534,by decide⟩ = (⟨450912563,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4534,by decide⟩ = (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4534_0_0j0
  · exact n4534_0_0j1
  · exact n4534_0_0j2
  · exact n4534_0_0j3
  · exact n4534_0_0j4
  · exact n4534_0_0j5
  · exact n4534_0_0j6
  · exact n4534_0_0j7
  · exact n4534_0_0j8
  · exact n4534_0_0j9
  · exact n4534_0_0j10
private theorem n4535_0_0j0 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t0
private theorem n4535_0_0j1 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t1
private theorem n4535_0_0j2 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t2
private theorem n4535_0_0j3 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t3
private theorem n4535_0_0j5 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t5
private theorem n4535_0_0j6 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4535_0_0v (fun _ => activeSpan127) n4535_0_0t6
private theorem n4535_0_0j7 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t7
private theorem n4535_0_0j8 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t8
private theorem n4535_0_0j9 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4535_0_0v (by simp) n4535_0_0t9
private theorem n4535_0_0j4 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4535_valid endpointValue4536_valid endpointPass4535_4
private theorem n4535_0_0j10 : SpanFeatureComponent (atomOwner ⟨4535,by decide⟩) 127 (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) (⟨133607767,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4535_valid endpointValue4536_valid endpointPass4535_10
theorem atomReplay4535 : Numerics.SpanFeatureBounds (atomOwner ⟨4535,by decide⟩) (atomSpan ⟨4535,by decide⟩) (atomLeft ⟨4535,by decide⟩) (atomRight ⟨4535,by decide⟩) := by
  have hs : atomSpan ⟨4535,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4535,by decide⟩ = (⟨28858840723,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4535,by decide⟩ = (⟨133607767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4535_0_0j0
  · exact n4535_0_0j1
  · exact n4535_0_0j2
  · exact n4535_0_0j3
  · exact n4535_0_0j4
  · exact n4535_0_0j5
  · exact n4535_0_0j6
  · exact n4535_0_0j7
  · exact n4535_0_0j8
  · exact n4535_0_0j9
  · exact n4535_0_0j10
private theorem n4536_0_0j0 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t0
private theorem n4536_0_0j1 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t1
private theorem n4536_0_0j2 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t2
private theorem n4536_0_0j3 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t3
private theorem n4536_0_0j5 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t5
private theorem n4536_0_0j6 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4536_0_0v (fun _ => activeSpan127) n4536_0_0t6
private theorem n4536_0_0j7 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t7
private theorem n4536_0_0j8 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t8
private theorem n4536_0_0j9 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4536_0_0v (by simp) n4536_0_0t9
private theorem n4536_0_0j4 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4536_valid endpointValue4537_valid endpointPass4536_4
private theorem n4536_0_0j10 : SpanFeatureComponent (atomOwner ⟨4536,by decide⟩) 127 (⟨133607767,209715200,by decide,by decide⟩ : ℚ) (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4536_valid endpointValue4537_valid endpointPass4536_10
theorem atomReplay4536 : Numerics.SpanFeatureBounds (atomOwner ⟨4536,by decide⟩) (atomSpan ⟨4536,by decide⟩) (atomLeft ⟨4536,by decide⟩) (atomRight ⟨4536,by decide⟩) := by
  have hs : atomSpan ⟨4536,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4536,by decide⟩ = (⟨133607767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4536,by decide⟩ = (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4536_0_0j0
  · exact n4536_0_0j1
  · exact n4536_0_0j2
  · exact n4536_0_0j3
  · exact n4536_0_0j4
  · exact n4536_0_0j5
  · exact n4536_0_0j6
  · exact n4536_0_0j7
  · exact n4536_0_0j8
  · exact n4536_0_0j9
  · exact n4536_0_0j10
private theorem n4537_0_0j0 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t0
private theorem n4537_0_0j1 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t1
private theorem n4537_0_0j2 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t2
private theorem n4537_0_0j3 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t3
private theorem n4537_0_0j5 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t5
private theorem n4537_0_0j6 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4537_0_0v (fun _ => activeSpan127) n4537_0_0t6
private theorem n4537_0_0j7 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t7
private theorem n4537_0_0j8 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t8
private theorem n4537_0_0j9 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4537_0_0v (by simp) n4537_0_0t9
private theorem n4537_0_0j4 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4537_valid endpointValue4538_valid endpointPass4537_4
private theorem n4537_0_0j10 : SpanFeatureComponent (atomOwner ⟨4537,by decide⟩) 127 (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) (⟨11273497,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4537_valid endpointValue4538_valid endpointPass4537_10
theorem atomReplay4537 : Numerics.SpanFeatureBounds (atomOwner ⟨4537,by decide⟩) (atomSpan ⟨4537,by decide⟩) (atomLeft ⟨4537,by decide⟩) (atomRight ⟨4537,by decide⟩) := by
  have hs : atomSpan ⟨4537,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4537,by decide⟩ = (⟨28859714873,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4537,by decide⟩ = (⟨11273497,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4537_0_0j0
  · exact n4537_0_0j1
  · exact n4537_0_0j2
  · exact n4537_0_0j3
  · exact n4537_0_0j4
  · exact n4537_0_0j5
  · exact n4537_0_0j6
  · exact n4537_0_0j7
  · exact n4537_0_0j8
  · exact n4537_0_0j9
  · exact n4537_0_0j10
private theorem n4538_0_0j0 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t0
private theorem n4538_0_0j1 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t1
private theorem n4538_0_0j2 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t2
private theorem n4538_0_0j3 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t3
private theorem n4538_0_0j5 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t5
private theorem n4538_0_0j6 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4538_0_0v (fun _ => activeSpan127) n4538_0_0t6
private theorem n4538_0_0j7 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t7
private theorem n4538_0_0j8 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t8
private theorem n4538_0_0j9 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4538_0_0v (by simp) n4538_0_0t9
private theorem n4538_0_0j4 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4538_valid endpointValue4539_valid endpointPass4538_4
private theorem n4538_0_0j10 : SpanFeatureComponent (atomOwner ⟨4538,by decide⟩) 127 (⟨11273497,17694720,by decide,by decide⟩ : ℚ) (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4538_valid endpointValue4539_valid endpointPass4538_10
theorem atomReplay4538 : Numerics.SpanFeatureBounds (atomOwner ⟨4538,by decide⟩) (atomSpan ⟨4538,by decide⟩) (atomLeft ⟨4538,by decide⟩) (atomRight ⟨4538,by decide⟩) := by
  have hs : atomSpan ⟨4538,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4538,by decide⟩ = (⟨11273497,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4538,by decide⟩ = (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4538_0_0j0
  · exact n4538_0_0j1
  · exact n4538_0_0j2
  · exact n4538_0_0j3
  · exact n4538_0_0j4
  · exact n4538_0_0j5
  · exact n4538_0_0j6
  · exact n4538_0_0j7
  · exact n4538_0_0j8
  · exact n4538_0_0j9
  · exact n4538_0_0j10
private theorem n4539_0_0j0 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t0
private theorem n4539_0_0j1 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t1
private theorem n4539_0_0j2 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t2
private theorem n4539_0_0j3 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t3
private theorem n4539_0_0j5 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t5
private theorem n4539_0_0j6 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4539_0_0v (fun _ => activeSpan127) n4539_0_0t6
private theorem n4539_0_0j7 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t7
private theorem n4539_0_0j8 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t8
private theorem n4539_0_0j9 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4539_0_0v (by simp) n4539_0_0t9
private theorem n4539_0_0j4 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4539_valid endpointValue4540_valid endpointPass4539_4
private theorem n4539_0_0j10 : SpanFeatureComponent (atomOwner ⟨4539,by decide⟩) 127 (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4539_valid endpointValue4540_valid endpointPass4539_10
theorem atomReplay4539 : Numerics.SpanFeatureBounds (atomOwner ⟨4539,by decide⟩) (atomSpan ⟨4539,by decide⟩) (atomLeft ⟨4539,by decide⟩) (atomRight ⟨4539,by decide⟩) := by
  have hs : atomSpan ⟨4539,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4539,by decide⟩ = (⟨1068910741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4539,by decide⟩ = (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4539_0_0j0
  · exact n4539_0_0j1
  · exact n4539_0_0j2
  · exact n4539_0_0j3
  · exact n4539_0_0j4
  · exact n4539_0_0j5
  · exact n4539_0_0j6
  · exact n4539_0_0j7
  · exact n4539_0_0j8
  · exact n4539_0_0j9
  · exact n4539_0_0j10
private theorem n4540_0_0j0 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t0
private theorem n4540_0_0j1 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t1
private theorem n4540_0_0j2 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t2
private theorem n4540_0_0j3 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t3
private theorem n4540_0_0j5 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t5
private theorem n4540_0_0j6 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4540_0_0v (fun _ => activeSpan127) n4540_0_0t6
private theorem n4540_0_0j7 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t7
private theorem n4540_0_0j8 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t8
private theorem n4540_0_0j9 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4540_0_0v (by simp) n4540_0_0t9
private theorem n4540_0_0j4 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4540_valid endpointValue4541_valid endpointPass4540_4
private theorem n4540_0_0j10 : SpanFeatureComponent (atomOwner ⟨4540,by decide⟩) 127 (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4540_valid endpointValue4541_valid endpointPass4540_10
theorem atomReplay4540 : Numerics.SpanFeatureBounds (atomOwner ⟨4540,by decide⟩) (atomSpan ⟨4540,by decide⟩) (atomLeft ⟨4540,by decide⟩) (atomRight ⟨4540,by decide⟩) := by
  have hs : atomSpan ⟨4540,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4540,by decide⟩ = (⟨3607628491,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4540,by decide⟩ = (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4540_0_0j0
  · exact n4540_0_0j1
  · exact n4540_0_0j2
  · exact n4540_0_0j3
  · exact n4540_0_0j4
  · exact n4540_0_0j5
  · exact n4540_0_0j6
  · exact n4540_0_0j7
  · exact n4540_0_0j8
  · exact n4540_0_0j9
  · exact n4540_0_0j10
private theorem n4541_0_0j0 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t0
private theorem n4541_0_0j1 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t1
private theorem n4541_0_0j2 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t2
private theorem n4541_0_0j3 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t3
private theorem n4541_0_0j5 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t5
private theorem n4541_0_0j6 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4541_0_0v (fun _ => activeSpan127) n4541_0_0t6
private theorem n4541_0_0j7 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t7
private theorem n4541_0_0j8 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t8
private theorem n4541_0_0j9 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4541_0_0v (by simp) n4541_0_0t9
private theorem n4541_0_0j4 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4541_valid endpointValue4542_valid endpointPass4541_4
private theorem n4541_0_0j10 : SpanFeatureComponent (atomOwner ⟨4541,by decide⟩) 127 (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) (⟨16702491,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4541_valid endpointValue4542_valid endpointPass4541_10
theorem atomReplay4541 : Numerics.SpanFeatureBounds (atomOwner ⟨4541,by decide⟩) (atomSpan ⟨4541,by decide⟩) (atomLeft ⟨4541,by decide⟩) (atomRight ⟨4541,by decide⟩) := by
  have hs : atomSpan ⟨4541,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4541,by decide⟩ = (⟨28861466077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4541,by decide⟩ = (⟨16702491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4541_0_0j0
  · exact n4541_0_0j1
  · exact n4541_0_0j2
  · exact n4541_0_0j3
  · exact n4541_0_0j4
  · exact n4541_0_0j5
  · exact n4541_0_0j6
  · exact n4541_0_0j7
  · exact n4541_0_0j8
  · exact n4541_0_0j9
  · exact n4541_0_0j10
private theorem n4542_0_0j0 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t0
private theorem n4542_0_0j1 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t1
private theorem n4542_0_0j2 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t2
private theorem n4542_0_0j3 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t3
private theorem n4542_0_0j5 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t5
private theorem n4542_0_0j6 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4542_0_0v (fun _ => activeSpan127) n4542_0_0t6
private theorem n4542_0_0j7 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t7
private theorem n4542_0_0j8 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t8
private theorem n4542_0_0j9 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4542_0_0v (by simp) n4542_0_0t9
private theorem n4542_0_0j4 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4542_valid endpointValue4543_valid endpointPass4542_4
private theorem n4542_0_0j10 : SpanFeatureComponent (atomOwner ⟨4542,by decide⟩) 127 (⟨16702491,26214400,by decide,by decide⟩ : ℚ) (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4542_valid endpointValue4543_valid endpointPass4542_10
theorem atomReplay4542 : Numerics.SpanFeatureBounds (atomOwner ⟨4542,by decide⟩) (atomSpan ⟨4542,by decide⟩) (atomLeft ⟨4542,by decide⟩) (atomRight ⟨4542,by decide⟩) := by
  have hs : atomSpan ⟨4542,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4542,by decide⟩ = (⟨16702491,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4542,by decide⟩ = (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4542_0_0j0
  · exact n4542_0_0j1
  · exact n4542_0_0j2
  · exact n4542_0_0j3
  · exact n4542_0_0j4
  · exact n4542_0_0j5
  · exact n4542_0_0j6
  · exact n4542_0_0j7
  · exact n4542_0_0j8
  · exact n4542_0_0j9
  · exact n4542_0_0j10
private theorem n4543_0_0j0 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t0
private theorem n4543_0_0j1 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t1
private theorem n4543_0_0j2 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t2
private theorem n4543_0_0j3 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t3
private theorem n4543_0_0j5 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t5
private theorem n4543_0_0j6 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4543_0_0v (fun _ => activeSpan127) n4543_0_0t6
private theorem n4543_0_0j7 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t7
private theorem n4543_0_0j8 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t8
private theorem n4543_0_0j9 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4543_0_0v (by simp) n4543_0_0t9
private theorem n4543_0_0j4 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4543_valid endpointValue4544_valid endpointPass4543_4
private theorem n4543_0_0j10 : SpanFeatureComponent (atomOwner ⟨4543,by decide⟩) 127 (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4543_valid endpointValue4544_valid endpointPass4543_10
theorem atomReplay4543 : Numerics.SpanFeatureBounds (atomOwner ⟨4543,by decide⟩) (atomSpan ⟨4543,by decide⟩) (atomLeft ⟨4543,by decide⟩) (atomRight ⟨4543,by decide⟩) := by
  have hs : atomSpan ⟨4543,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4543,by decide⟩ = (⟨5772468607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4543,by decide⟩ = (⟨3607847729,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4543_0_0j0
  · exact n4543_0_0j1
  · exact n4543_0_0j2
  · exact n4543_0_0j3
  · exact n4543_0_0j4
  · exact n4543_0_0j5
  · exact n4543_0_0j6
  · exact n4543_0_0j7
  · exact n4543_0_0j8
  · exact n4543_0_0j9
  · exact n4543_0_0j10

theorem replayPart141 : CoversIndices AtomReplayed 4512 4544 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4512 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4512
  · intro h
    exact atomReplay4513
  · intro h
    exact atomReplay4514
  · intro h
    exact atomReplay4515
  · intro h
    exact atomReplay4516
  · intro h
    exact atomReplay4517
  · intro h
    exact atomReplay4518
  · intro h
    exact atomReplay4519
  · intro h
    exact atomReplay4520
  · intro h
    exact atomReplay4521
  · intro h
    exact atomReplay4522
  · intro h
    exact atomReplay4523
  · intro h
    exact atomReplay4524
  · intro h
    exact atomReplay4525
  · intro h
    exact atomReplay4526
  · intro h
    exact atomReplay4527
  · intro h
    exact atomReplay4528
  · intro h
    exact atomReplay4529
  · intro h
    exact atomReplay4530
  · intro h
    exact atomReplay4531
  · intro h
    exact atomReplay4532
  · intro h
    exact atomReplay4533
  · intro h
    exact atomReplay4534
  · intro h
    exact atomReplay4535
  · intro h
    exact atomReplay4536
  · intro h
    exact atomReplay4537
  · intro h
    exact atomReplay4538
  · intro h
    exact atomReplay4539
  · intro h
    exact atomReplay4540
  · intro h
    exact atomReplay4541
  · intro h
    exact atomReplay4542
  · intro h
    exact atomReplay4543
end Frankl.CertificateFeature
