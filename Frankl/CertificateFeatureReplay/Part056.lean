import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part056
import Frankl.CertificateFeatureReplay.Part054
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1792_0_0j0 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t0
private theorem n1792_0_0j1 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t1
private theorem n1792_0_0j2 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t2
private theorem n1792_0_0j3 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t3
private theorem n1792_0_0j5 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t5
private theorem n1792_0_0j6 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1792_0_0v (fun _ => activeSpan122) n1792_0_0t6
private theorem n1792_0_0j7 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t7
private theorem n1792_0_0j8 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t8
private theorem n1792_0_0j9 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1792_0_0v (by simp) n1792_0_0t9
private theorem n1792_0_0j4 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1792_valid endpointValue1793_valid endpointPass1792_4
private theorem n1792_0_0j10 : SpanFeatureComponent (atomOwner ⟨1792,by decide⟩) 122 (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1792_valid endpointValue1793_valid endpointPass1792_10
theorem atomReplay1792 : Numerics.SpanFeatureBounds (atomOwner ⟨1792,by decide⟩) (atomSpan ⟨1792,by decide⟩) (atomLeft ⟨1792,by decide⟩) (atomRight ⟨1792,by decide⟩) := by
  have hs : atomSpan ⟨1792,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1792,by decide⟩ = (⟨3480521219,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1792,by decide⟩ = (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1792_0_0j0
  · exact n1792_0_0j1
  · exact n1792_0_0j2
  · exact n1792_0_0j3
  · exact n1792_0_0j4
  · exact n1792_0_0j5
  · exact n1792_0_0j6
  · exact n1792_0_0j7
  · exact n1792_0_0j8
  · exact n1792_0_0j9
  · exact n1792_0_0j10
private theorem n1793_0_0j0 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t0
private theorem n1793_0_0j1 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t1
private theorem n1793_0_0j2 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t2
private theorem n1793_0_0j3 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t3
private theorem n1793_0_0j5 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t5
private theorem n1793_0_0j6 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1793_0_0v (fun _ => activeSpan122) n1793_0_0t6
private theorem n1793_0_0j7 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t7
private theorem n1793_0_0j8 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t8
private theorem n1793_0_0j9 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1793_0_0v (by simp) n1793_0_0t9
private theorem n1793_0_0j4 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1793_valid endpointValue1794_valid endpointPass1793_4
private theorem n1793_0_0j10 : SpanFeatureComponent (atomOwner ⟨1793,by decide⟩) 122 (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) (⟨435072293,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1793_valid endpointValue1794_valid endpointPass1793_10
theorem atomReplay1793 : Numerics.SpanFeatureBounds (atomOwner ⟨1793,by decide⟩) (atomSpan ⟨1793,by decide⟩) (atomLeft ⟨1793,by decide⟩) (atomRight ⟨1793,by decide⟩) := by
  have hs : atomSpan ⟨1793,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1793,by decide⟩ = (⟨1031274039,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1793,by decide⟩ = (⟨435072293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1793_0_0j0
  · exact n1793_0_0j1
  · exact n1793_0_0j2
  · exact n1793_0_0j3
  · exact n1793_0_0j4
  · exact n1793_0_0j5
  · exact n1793_0_0j6
  · exact n1793_0_0j7
  · exact n1793_0_0j8
  · exact n1793_0_0j9
  · exact n1793_0_0j10
private theorem n1794_0_0j0 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t0
private theorem n1794_0_0j1 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t1
private theorem n1794_0_0j2 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t2
private theorem n1794_0_0j3 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t3
private theorem n1794_0_0j5 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t5
private theorem n1794_0_0j6 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1794_0_0v (fun _ => activeSpan122) n1794_0_0t6
private theorem n1794_0_0j7 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t7
private theorem n1794_0_0j8 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t8
private theorem n1794_0_0j9 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1794_0_0v (by simp) n1794_0_0t9
private theorem n1794_0_0j4 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1794_valid endpointValue1795_valid endpointPass1794_4
private theorem n1794_0_0j10 : SpanFeatureComponent (atomOwner ⟨1794,by decide⟩) 122 (⟨435072293,707788800,by decide,by decide⟩ : ℚ) (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1794_valid endpointValue1795_valid endpointPass1794_10
theorem atomReplay1794 : Numerics.SpanFeatureBounds (atomOwner ⟨1794,by decide⟩) (atomSpan ⟨1794,by decide⟩) (atomLeft ⟨1794,by decide⟩) (atomRight ⟨1794,by decide⟩) := by
  have hs : atomSpan ⟨1794,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1794,by decide⟩ = (⟨435072293,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1794,by decide⟩ = (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1794_0_0j0
  · exact n1794_0_0j1
  · exact n1794_0_0j2
  · exact n1794_0_0j3
  · exact n1794_0_0j4
  · exact n1794_0_0j5
  · exact n1794_0_0j6
  · exact n1794_0_0j7
  · exact n1794_0_0j8
  · exact n1794_0_0j9
  · exact n1794_0_0j10
private theorem n1795_0_0j0 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t0
private theorem n1795_0_0j1 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t1
private theorem n1795_0_0j2 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t2
private theorem n1795_0_0j3 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t3
private theorem n1795_0_0j5 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t5
private theorem n1795_0_0j6 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1795_0_0v (fun _ => activeSpan122) n1795_0_0t6
private theorem n1795_0_0j7 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t7
private theorem n1795_0_0j8 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t8
private theorem n1795_0_0j9 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1795_0_0v (by simp) n1795_0_0t9
private theorem n1795_0_0j4 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1795_valid endpointValue1796_valid endpointPass1795_4
private theorem n1795_0_0j10 : SpanFeatureComponent (atomOwner ⟨1795,by decide⟩) 122 (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) (⟨25782479,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1795_valid endpointValue1796_valid endpointPass1795_10
theorem atomReplay1795 : Numerics.SpanFeatureBounds (atomOwner ⟨1795,by decide⟩) (atomSpan ⟨1795,by decide⟩) (atomLeft ⟨1795,by decide⟩) (atomRight ⟨1795,by decide⟩) := by
  have hs : atomSpan ⟨1795,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1795,by decide⟩ = (⟨27844852843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1795,by decide⟩ = (⟨25782479,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1795_0_0j0
  · exact n1795_0_0j1
  · exact n1795_0_0j2
  · exact n1795_0_0j3
  · exact n1795_0_0j4
  · exact n1795_0_0j5
  · exact n1795_0_0j6
  · exact n1795_0_0j7
  · exact n1795_0_0j8
  · exact n1795_0_0j9
  · exact n1795_0_0j10
private theorem n1796_0_0j0 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t0
private theorem n1796_0_0j1 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t1
private theorem n1796_0_0j2 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t2
private theorem n1796_0_0j3 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t3
private theorem n1796_0_0j5 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t5
private theorem n1796_0_0j6 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1796_0_0v (fun _ => activeSpan122) n1796_0_0t6
private theorem n1796_0_0j7 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t7
private theorem n1796_0_0j8 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t8
private theorem n1796_0_0j9 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1796_0_0v (by simp) n1796_0_0t9
private theorem n1796_0_0j4 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1796_valid endpointValue1797_valid endpointPass1796_4
private theorem n1796_0_0j10 : SpanFeatureComponent (atomOwner ⟨1796,by decide⟩) 122 (⟨25782479,41943040,by decide,by decide⟩ : ℚ) (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1796_valid endpointValue1797_valid endpointPass1796_10
theorem atomReplay1796 : Numerics.SpanFeatureBounds (atomOwner ⟨1796,by decide⟩) (atomSpan ⟨1796,by decide⟩) (atomLeft ⟨1796,by decide⟩) (atomRight ⟨1796,by decide⟩) := by
  have hs : atomSpan ⟨1796,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1796,by decide⟩ = (⟨25782479,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1796,by decide⟩ = (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1796_0_0j0
  · exact n1796_0_0j1
  · exact n1796_0_0j2
  · exact n1796_0_0j3
  · exact n1796_0_0j4
  · exact n1796_0_0j5
  · exact n1796_0_0j6
  · exact n1796_0_0j7
  · exact n1796_0_0j8
  · exact n1796_0_0j9
  · exact n1796_0_0j10
private theorem n1797_0_0j0 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t0
private theorem n1797_0_0j1 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t1
private theorem n1797_0_0j2 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t2
private theorem n1797_0_0j3 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t3
private theorem n1797_0_0j5 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t5
private theorem n1797_0_0j6 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1797_0_0v (fun _ => activeSpan122) n1797_0_0t6
private theorem n1797_0_0j7 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t7
private theorem n1797_0_0j8 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t8
private theorem n1797_0_0j9 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1797_0_0v (by simp) n1797_0_0t9
private theorem n1797_0_0j4 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1797_valid endpointValue1798_valid endpointPass1797_4
private theorem n1797_0_0j10 : SpanFeatureComponent (atomOwner ⟨1797,by decide⟩) 122 (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) (⟨6798223,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1797_valid endpointValue1798_valid endpointPass1797_10
theorem atomReplay1797 : Numerics.SpanFeatureBounds (atomOwner ⟨1797,by decide⟩) (atomSpan ⟨1797,by decide⟩) (atomLeft ⟨1797,by decide⟩) (atomRight ⟨1797,by decide⟩) := by
  have hs : atomSpan ⟨1797,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1797,by decide⟩ = (⟨27845300177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1797,by decide⟩ = (⟨6798223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1797_0_0j0
  · exact n1797_0_0j1
  · exact n1797_0_0j2
  · exact n1797_0_0j3
  · exact n1797_0_0j4
  · exact n1797_0_0j5
  · exact n1797_0_0j6
  · exact n1797_0_0j7
  · exact n1797_0_0j8
  · exact n1797_0_0j9
  · exact n1797_0_0j10
private theorem n1798_0_0j0 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t0
private theorem n1798_0_0j1 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t1
private theorem n1798_0_0j2 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t2
private theorem n1798_0_0j3 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t3
private theorem n1798_0_0j5 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t5
private theorem n1798_0_0j6 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1798_0_0v (fun _ => activeSpan122) n1798_0_0t6
private theorem n1798_0_0j7 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t7
private theorem n1798_0_0j8 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t8
private theorem n1798_0_0j9 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1798_0_0v (by simp) n1798_0_0t9
private theorem n1798_0_0j4 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1798_valid endpointValue1799_valid endpointPass1798_4
private theorem n1798_0_0j10 : SpanFeatureComponent (atomOwner ⟨1798,by decide⟩) 122 (⟨6798223,11059200,by decide,by decide⟩ : ℚ) (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1798_valid endpointValue1799_valid endpointPass1798_10
theorem atomReplay1798 : Numerics.SpanFeatureBounds (atomOwner ⟨1798,by decide⟩) (atomSpan ⟨1798,by decide⟩) (atomLeft ⟨1798,by decide⟩) (atomRight ⟨1798,by decide⟩) := by
  have hs : atomSpan ⟨1798,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1798,by decide⟩ = (⟨6798223,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1798,by decide⟩ = (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1798_0_0j0
  · exact n1798_0_0j1
  · exact n1798_0_0j2
  · exact n1798_0_0j3
  · exact n1798_0_0j4
  · exact n1798_0_0j5
  · exact n1798_0_0j6
  · exact n1798_0_0j7
  · exact n1798_0_0j8
  · exact n1798_0_0j9
  · exact n1798_0_0j10
private theorem n1799_0_0j0 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t0
private theorem n1799_0_0j1 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t1
private theorem n1799_0_0j2 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t2
private theorem n1799_0_0j3 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t3
private theorem n1799_0_0j5 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t5
private theorem n1799_0_0j6 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1799_0_0v (fun _ => activeSpan122) n1799_0_0t6
private theorem n1799_0_0j7 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t7
private theorem n1799_0_0j8 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t8
private theorem n1799_0_0j9 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1799_0_0v (by simp) n1799_0_0t9
private theorem n1799_0_0j4 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1799_valid endpointValue1800_valid endpointPass1799_4
private theorem n1799_0_0j10 : SpanFeatureComponent (atomOwner ⟨1799,by decide⟩) 122 (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1799_valid endpointValue1800_valid endpointPass1799_10
theorem atomReplay1799 : Numerics.SpanFeatureBounds (atomOwner ⟨1799,by decide⟩) (atomSpan ⟨1799,by decide⟩) (atomLeft ⟨1799,by decide⟩) (atomRight ⟨1799,by decide⟩) := by
  have hs : atomSpan ⟨1799,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1799,by decide⟩ = (⟨1031323741,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1799,by decide⟩ = (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1799_0_0j0
  · exact n1799_0_0j1
  · exact n1799_0_0j2
  · exact n1799_0_0j3
  · exact n1799_0_0j4
  · exact n1799_0_0j5
  · exact n1799_0_0j6
  · exact n1799_0_0j7
  · exact n1799_0_0j8
  · exact n1799_0_0j9
  · exact n1799_0_0j10
private theorem n1800_0_0j0 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t0
private theorem n1800_0_0j1 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t1
private theorem n1800_0_0j2 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t2
private theorem n1800_0_0j3 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t3
private theorem n1800_0_0j5 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t5
private theorem n1800_0_0j6 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1800_0_0v (fun _ => activeSpan122) n1800_0_0t6
private theorem n1800_0_0j7 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t7
private theorem n1800_0_0j8 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t8
private theorem n1800_0_0j9 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1800_0_0v (by simp) n1800_0_0t9
private theorem n1800_0_0j4 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1800_valid endpointValue1801_valid endpointPass1800_4
private theorem n1800_0_0j10 : SpanFeatureComponent (atomOwner ⟨1800,by decide⟩) 122 (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1800_valid endpointValue1801_valid endpointPass1800_10
theorem atomReplay1800 : Numerics.SpanFeatureBounds (atomOwner ⟨1800,by decide⟩) (atomSpan ⟨1800,by decide⟩) (atomLeft ⟨1800,by decide⟩) (atomRight ⟨1800,by decide⟩) := by
  have hs : atomSpan ⟨1800,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1800,by decide⟩ = (⟨3480744871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1800,by decide⟩ = (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1800_0_0j0
  · exact n1800_0_0j1
  · exact n1800_0_0j2
  · exact n1800_0_0j3
  · exact n1800_0_0j4
  · exact n1800_0_0j5
  · exact n1800_0_0j6
  · exact n1800_0_0j7
  · exact n1800_0_0j8
  · exact n1800_0_0j9
  · exact n1800_0_0j10
private theorem n1801_0_0j0 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t0
private theorem n1801_0_0j1 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t1
private theorem n1801_0_0j2 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t2
private theorem n1801_0_0j3 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t3
private theorem n1801_0_0j5 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t5
private theorem n1801_0_0j6 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1801_0_0v (fun _ => activeSpan122) n1801_0_0t6
private theorem n1801_0_0j7 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t7
private theorem n1801_0_0j8 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t8
private theorem n1801_0_0j9 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1801_0_0v (by simp) n1801_0_0t9
private theorem n1801_0_0j4 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1801_valid endpointValue1802_valid endpointPass1801_4
private theorem n1801_0_0j10 : SpanFeatureComponent (atomOwner ⟨1801,by decide⟩) 122 (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) (⟨16114809,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1801_valid endpointValue1802_valid endpointPass1801_10
theorem atomReplay1801 : Numerics.SpanFeatureBounds (atomOwner ⟨1801,by decide⟩) (atomSpan ⟨1801,by decide⟩) (atomLeft ⟨1801,by decide⟩) (atomRight ⟨1801,by decide⟩) := by
  have hs : atomSpan ⟨1801,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1801,by decide⟩ = (⟨5569235057,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1801,by decide⟩ = (⟨16114809,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1801_0_0j0
  · exact n1801_0_0j1
  · exact n1801_0_0j2
  · exact n1801_0_0j3
  · exact n1801_0_0j4
  · exact n1801_0_0j5
  · exact n1801_0_0j6
  · exact n1801_0_0j7
  · exact n1801_0_0j8
  · exact n1801_0_0j9
  · exact n1801_0_0j10
private theorem n1802_0_0j0 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t0
private theorem n1802_0_0j1 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t1
private theorem n1802_0_0j2 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t2
private theorem n1802_0_0j3 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t3
private theorem n1802_0_0j5 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t5
private theorem n1802_0_0j6 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1802_0_0v (fun _ => activeSpan122) n1802_0_0t6
private theorem n1802_0_0j7 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t7
private theorem n1802_0_0j8 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t8
private theorem n1802_0_0j9 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1802_0_0v (by simp) n1802_0_0t9
private theorem n1802_0_0j4 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1802_valid endpointValue1803_valid endpointPass1802_4
private theorem n1802_0_0j10 : SpanFeatureComponent (atomOwner ⟨1802,by decide⟩) 122 (⟨16114809,26214400,by decide,by decide⟩ : ℚ) (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1802_valid endpointValue1803_valid endpointPass1802_10
theorem atomReplay1802 : Numerics.SpanFeatureBounds (atomOwner ⟨1802,by decide⟩) (atomSpan ⟨1802,by decide⟩) (atomLeft ⟨1802,by decide⟩) (atomRight ⟨1802,by decide⟩) := by
  have hs : atomSpan ⟨1802,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1802,by decide⟩ = (⟨16114809,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1802,by decide⟩ = (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1802_0_0j0
  · exact n1802_0_0j1
  · exact n1802_0_0j2
  · exact n1802_0_0j3
  · exact n1802_0_0j4
  · exact n1802_0_0j5
  · exact n1802_0_0j6
  · exact n1802_0_0j7
  · exact n1802_0_0j8
  · exact n1802_0_0j9
  · exact n1802_0_0j10
private theorem n1803_0_0j0 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t0
private theorem n1803_0_0j1 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t1
private theorem n1803_0_0j2 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t2
private theorem n1803_0_0j3 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t3
private theorem n1803_0_0j5 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t5
private theorem n1803_0_0j6 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1803_0_0v (fun _ => activeSpan122) n1803_0_0t6
private theorem n1803_0_0j7 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t7
private theorem n1803_0_0j8 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t8
private theorem n1803_0_0j9 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1803_0_0v (by simp) n1803_0_0t9
private theorem n1803_0_0j4 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1803_valid endpointValue1804_valid endpointPass1803_4
private theorem n1803_0_0j10 : SpanFeatureComponent (atomOwner ⟨1803,by decide⟩) 122 (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1803_valid endpointValue1804_valid endpointPass1803_10
theorem atomReplay1803 : Numerics.SpanFeatureBounds (atomOwner ⟨1803,by decide⟩) (atomSpan ⟨1803,by decide⟩) (atomLeft ⟨1803,by decide⟩) (atomRight ⟨1803,by decide⟩) := by
  have hs : atomSpan ⟨1803,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1803,by decide⟩ = (⟨27846602963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1803,by decide⟩ = (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1803_0_0j0
  · exact n1803_0_0j1
  · exact n1803_0_0j2
  · exact n1803_0_0j3
  · exact n1803_0_0j4
  · exact n1803_0_0j5
  · exact n1803_0_0j6
  · exact n1803_0_0j7
  · exact n1803_0_0j8
  · exact n1803_0_0j9
  · exact n1803_0_0j10
private theorem n1804_0_0j0 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t0
private theorem n1804_0_0j1 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t1
private theorem n1804_0_0j2 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t2
private theorem n1804_0_0j3 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t3
private theorem n1804_0_0j5 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t5
private theorem n1804_0_0j6 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1804_0_0v (fun _ => activeSpan122) n1804_0_0t6
private theorem n1804_0_0j7 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t7
private theorem n1804_0_0j8 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t8
private theorem n1804_0_0j9 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1804_0_0v (by simp) n1804_0_0t9
private theorem n1804_0_0j4 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1804_valid endpointValue1805_valid endpointPass1804_4
private theorem n1804_0_0j10 : SpanFeatureComponent (atomOwner ⟨1804,by decide⟩) 122 (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1804_valid endpointValue1805_valid endpointPass1804_10
theorem atomReplay1804 : Numerics.SpanFeatureBounds (atomOwner ⟨1804,by decide⟩) (atomSpan ⟨1804,by decide⟩) (atomLeft ⟨1804,by decide⟩) (atomRight ⟨1804,by decide⟩) := by
  have hs : atomSpan ⟨1804,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1804,by decide⟩ = (⟨3480851789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1804,by decide⟩ = (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1804_0_0j0
  · exact n1804_0_0j1
  · exact n1804_0_0j2
  · exact n1804_0_0j3
  · exact n1804_0_0j4
  · exact n1804_0_0j5
  · exact n1804_0_0j6
  · exact n1804_0_0j7
  · exact n1804_0_0j8
  · exact n1804_0_0j9
  · exact n1804_0_0j10
private theorem n1805_0_0j0 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t0
private theorem n1805_0_0j1 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t1
private theorem n1805_0_0j2 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t2
private theorem n1805_0_0j3 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t3
private theorem n1805_0_0j5 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t5
private theorem n1805_0_0j6 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1805_0_0v (fun _ => activeSpan122) n1805_0_0t6
private theorem n1805_0_0j7 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t7
private theorem n1805_0_0j8 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t8
private theorem n1805_0_0j9 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1805_0_0v (by simp) n1805_0_0t9
private theorem n1805_0_0j4 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1805_valid endpointValue1806_valid endpointPass1805_4
private theorem n1805_0_0j10 : SpanFeatureComponent (atomOwner ⟨1805,by decide⟩) 122 (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) (⟨2175565,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1805_valid endpointValue1806_valid endpointPass1805_10
theorem atomReplay1805 : Numerics.SpanFeatureBounds (atomOwner ⟨1805,by decide⟩) (atomSpan ⟨1805,by decide⟩) (atomLeft ⟨1805,by decide⟩) (atomRight ⟨1805,by decide⟩) := by
  have hs : atomSpan ⟨1805,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1805,by decide⟩ = (⟨1031371259,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1805,by decide⟩ = (⟨2175565,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1805_0_0j0
  · exact n1805_0_0j1
  · exact n1805_0_0j2
  · exact n1805_0_0j3
  · exact n1805_0_0j4
  · exact n1805_0_0j5
  · exact n1805_0_0j6
  · exact n1805_0_0j7
  · exact n1805_0_0j8
  · exact n1805_0_0j9
  · exact n1805_0_0j10
private theorem n1806_0_0j0 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t0
private theorem n1806_0_0j1 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t1
private theorem n1806_0_0j2 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t2
private theorem n1806_0_0j3 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t3
private theorem n1806_0_0j5 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t5
private theorem n1806_0_0j6 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1806_0_0v (fun _ => activeSpan122) n1806_0_0t6
private theorem n1806_0_0j7 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t7
private theorem n1806_0_0j8 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t8
private theorem n1806_0_0j9 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1806_0_0v (by simp) n1806_0_0t9
private theorem n1806_0_0j4 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1806_valid endpointValue1807_valid endpointPass1806_4
private theorem n1806_0_0j10 : SpanFeatureComponent (atomOwner ⟨1806,by decide⟩) 122 (⟨2175565,3538944,by decide,by decide⟩ : ℚ) (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1806_valid endpointValue1807_valid endpointPass1806_10
theorem atomReplay1806 : Numerics.SpanFeatureBounds (atomOwner ⟨1806,by decide⟩) (atomSpan ⟨1806,by decide⟩) (atomLeft ⟨1806,by decide⟩) (atomRight ⟨1806,by decide⟩) := by
  have hs : atomSpan ⟨1806,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1806,by decide⟩ = (⟨2175565,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1806,by decide⟩ = (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1806_0_0j0
  · exact n1806_0_0j1
  · exact n1806_0_0j2
  · exact n1806_0_0j3
  · exact n1806_0_0j4
  · exact n1806_0_0j5
  · exact n1806_0_0j6
  · exact n1806_0_0j7
  · exact n1806_0_0j8
  · exact n1806_0_0j9
  · exact n1806_0_0j10
private theorem n1807_0_0j0 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t0
private theorem n1807_0_0j1 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t1
private theorem n1807_0_0j2 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t2
private theorem n1807_0_0j3 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t3
private theorem n1807_0_0j5 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t5
private theorem n1807_0_0j6 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1807_0_0v (fun _ => activeSpan122) n1807_0_0t6
private theorem n1807_0_0j7 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t7
private theorem n1807_0_0j8 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t8
private theorem n1807_0_0j9 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1807_0_0v (by simp) n1807_0_0t9
private theorem n1807_0_0j4 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1807_valid endpointValue1808_valid endpointPass1807_4
private theorem n1807_0_0j10 : SpanFeatureComponent (atomOwner ⟨1807,by decide⟩) 122 (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) (⟨128924273,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1807_valid endpointValue1808_valid endpointPass1807_10
theorem atomReplay1807 : Numerics.SpanFeatureBounds (atomOwner ⟨1807,by decide⟩) (atomSpan ⟨1807,by decide⟩) (atomLeft ⟨1807,by decide⟩) (atomRight ⟨1807,by decide⟩) := by
  have hs : atomSpan ⟨1807,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1807,by decide⟩ = (⟨27847438327,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1807,by decide⟩ = (⟨128924273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1807_0_0j0
  · exact n1807_0_0j1
  · exact n1807_0_0j2
  · exact n1807_0_0j3
  · exact n1807_0_0j4
  · exact n1807_0_0j5
  · exact n1807_0_0j6
  · exact n1807_0_0j7
  · exact n1807_0_0j8
  · exact n1807_0_0j9
  · exact n1807_0_0j10
private theorem n1808_0_0j0 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t0
private theorem n1808_0_0j1 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t1
private theorem n1808_0_0j2 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t2
private theorem n1808_0_0j3 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t3
private theorem n1808_0_0j5 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t5
private theorem n1808_0_0j6 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1808_0_0v (fun _ => activeSpan122) n1808_0_0t6
private theorem n1808_0_0j7 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t7
private theorem n1808_0_0j8 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t8
private theorem n1808_0_0j9 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1808_0_0v (by simp) n1808_0_0t9
private theorem n1808_0_0j4 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1808_valid endpointValue1809_valid endpointPass1808_4
private theorem n1808_0_0j10 : SpanFeatureComponent (atomOwner ⟨1808,by decide⟩) 122 (⟨128924273,209715200,by decide,by decide⟩ : ℚ) (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1808_valid endpointValue1809_valid endpointPass1808_10
theorem atomReplay1808 : Numerics.SpanFeatureBounds (atomOwner ⟨1808,by decide⟩) (atomSpan ⟨1808,by decide⟩) (atomLeft ⟨1808,by decide⟩) (atomRight ⟨1808,by decide⟩) := by
  have hs : atomSpan ⟨1808,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1808,by decide⟩ = (⟨128924273,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1808,by decide⟩ = (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1808_0_0j0
  · exact n1808_0_0j1
  · exact n1808_0_0j2
  · exact n1808_0_0j3
  · exact n1808_0_0j4
  · exact n1808_0_0j5
  · exact n1808_0_0j6
  · exact n1808_0_0j7
  · exact n1808_0_0j8
  · exact n1808_0_0j9
  · exact n1808_0_0j10
private theorem n1809_0_0j0 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t0
private theorem n1809_0_0j1 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t1
private theorem n1809_0_0j2 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t2
private theorem n1809_0_0j3 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t3
private theorem n1809_0_0j5 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t5
private theorem n1809_0_0j6 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1809_0_0v (fun _ => activeSpan122) n1809_0_0t6
private theorem n1809_0_0j7 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t7
private theorem n1809_0_0j8 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t8
private theorem n1809_0_0j9 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1809_0_0v (by simp) n1809_0_0t9
private theorem n1809_0_0j4 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1809_valid endpointValue1810_valid endpointPass1809_4
private theorem n1809_0_0j10 : SpanFeatureComponent (atomOwner ⟨1809,by decide⟩) 122 (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) (⟨435125737,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1809_valid endpointValue1810_valid endpointPass1809_10
theorem atomReplay1809 : Numerics.SpanFeatureBounds (atomOwner ⟨1809,by decide⟩) (atomSpan ⟨1809,by decide⟩) (atomLeft ⟨1809,by decide⟩) (atomRight ⟨1809,by decide⟩) := by
  have hs : atomSpan ⟨1809,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1809,by decide⟩ = (⟨27847845917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1809,by decide⟩ = (⟨435125737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1809_0_0j0
  · exact n1809_0_0j1
  · exact n1809_0_0j2
  · exact n1809_0_0j3
  · exact n1809_0_0j4
  · exact n1809_0_0j5
  · exact n1809_0_0j6
  · exact n1809_0_0j7
  · exact n1809_0_0j8
  · exact n1809_0_0j9
  · exact n1809_0_0j10
private theorem n1810_0_0j0 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t0
private theorem n1810_0_0j1 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t1
private theorem n1810_0_0j2 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t2
private theorem n1810_0_0j3 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t3
private theorem n1810_0_0j5 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t5
private theorem n1810_0_0j6 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1810_0_0v (fun _ => activeSpan122) n1810_0_0t6
private theorem n1810_0_0j7 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t7
private theorem n1810_0_0j8 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t8
private theorem n1810_0_0j9 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1810_0_0v (by simp) n1810_0_0t9
private theorem n1810_0_0j4 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1810_valid endpointValue1811_valid endpointPass1810_4
private theorem n1810_0_0j10 : SpanFeatureComponent (atomOwner ⟨1810,by decide⟩) 122 (⟨435125737,707788800,by decide,by decide⟩ : ℚ) (⟨206283309,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1810_valid endpointValue1811_valid endpointPass1810_10
theorem atomReplay1810 : Numerics.SpanFeatureBounds (atomOwner ⟨1810,by decide⟩) (atomSpan ⟨1810,by decide⟩) (atomLeft ⟨1810,by decide⟩) (atomRight ⟨1810,by decide⟩) := by
  have hs : atomSpan ⟨1810,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1810,by decide⟩ = (⟨435125737,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1810,by decide⟩ = (⟨206283309,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1810_0_0j0
  · exact n1810_0_0j1
  · exact n1810_0_0j2
  · exact n1810_0_0j3
  · exact n1810_0_0j4
  · exact n1810_0_0j5
  · exact n1810_0_0j6
  · exact n1810_0_0j7
  · exact n1810_0_0j8
  · exact n1810_0_0j9
  · exact n1810_0_0j10
private theorem n1811_0_0j0 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t0
private theorem n1811_0_0j1 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t1
private theorem n1811_0_0j2 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t2
private theorem n1811_0_0j3 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t3
private theorem n1811_0_0j5 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t5
private theorem n1811_0_0j6 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1811_0_0v (fun _ => activeSpan122) n1811_0_0t6
private theorem n1811_0_0j7 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t7
private theorem n1811_0_0j8 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t8
private theorem n1811_0_0j9 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1811_0_0v (by simp) n1811_0_0t9
private theorem n1811_0_0j4 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1811_valid endpointValue1812_valid endpointPass1811_4
private theorem n1811_0_0j10 : SpanFeatureComponent (atomOwner ⟨1811,by decide⟩) 122 (⟨206283309,335544320,by decide,by decide⟩ : ℚ) (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1811_valid endpointValue1812_valid endpointPass1811_10
theorem atomReplay1811 : Numerics.SpanFeatureBounds (atomOwner ⟨1811,by decide⟩) (atomSpan ⟨1811,by decide⟩) (atomLeft ⟨1811,by decide⟩) (atomRight ⟨1811,by decide⟩) := by
  have hs : atomSpan ⟨1811,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1811,by decide⟩ = (⟨206283309,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1811,by decide⟩ = (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1811_0_0j0
  · exact n1811_0_0j1
  · exact n1811_0_0j2
  · exact n1811_0_0j3
  · exact n1811_0_0j4
  · exact n1811_0_0j5
  · exact n1811_0_0j6
  · exact n1811_0_0j7
  · exact n1811_0_0j8
  · exact n1811_0_0j9
  · exact n1811_0_0j10
private theorem n1812_0_0j0 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t0
private theorem n1812_0_0j1 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t1
private theorem n1812_0_0j2 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t2
private theorem n1812_0_0j3 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t3
private theorem n1812_0_0j5 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t5
private theorem n1812_0_0j6 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1812_0_0v (fun _ => activeSpan122) n1812_0_0t6
private theorem n1812_0_0j7 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t7
private theorem n1812_0_0j8 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t8
private theorem n1812_0_0j9 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1812_0_0v (by simp) n1812_0_0t9
private theorem n1812_0_0j4 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1812_valid endpointValue1813_valid endpointPass1812_4
private theorem n1812_0_0j10 : SpanFeatureComponent (atomOwner ⟨1812,by decide⟩) 122 (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1812_valid endpointValue1813_valid endpointPass1812_10
theorem atomReplay1812 : Numerics.SpanFeatureBounds (atomOwner ⟨1812,by decide⟩) (atomSpan ⟨1812,by decide⟩) (atomLeft ⟨1812,by decide⟩) (atomRight ⟨1812,by decide⟩) := by
  have hs : atomSpan ⟨1812,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1812,by decide⟩ = (⟨3481055569,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1812,by decide⟩ = (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1812_0_0j0
  · exact n1812_0_0j1
  · exact n1812_0_0j2
  · exact n1812_0_0j3
  · exact n1812_0_0j4
  · exact n1812_0_0j5
  · exact n1812_0_0j6
  · exact n1812_0_0j7
  · exact n1812_0_0j8
  · exact n1812_0_0j9
  · exact n1812_0_0j10
private theorem n1813_0_0j0 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t0
private theorem n1813_0_0j1 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t1
private theorem n1813_0_0j2 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t2
private theorem n1813_0_0j3 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t3
private theorem n1813_0_0j5 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t5
private theorem n1813_0_0j6 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1813_0_0v (fun _ => activeSpan122) n1813_0_0t6
private theorem n1813_0_0j7 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t7
private theorem n1813_0_0j8 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t8
private theorem n1813_0_0j9 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1813_0_0v (by simp) n1813_0_0t9
private theorem n1813_0_0j4 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1813_valid endpointValue1814_valid endpointPass1813_4
private theorem n1813_0_0j10 : SpanFeatureComponent (atomOwner ⟨1813,by decide⟩) 122 (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) (⟨31477,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1813_valid endpointValue1814_valid endpointPass1813_10
theorem atomReplay1813 : Numerics.SpanFeatureBounds (atomOwner ⟨1813,by decide⟩) (atomSpan ⟨1813,by decide⟩) (atomLeft ⟨1813,by decide⟩) (atomRight ⟨1813,by decide⟩) := by
  have hs : atomSpan ⟨1813,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1813,by decide⟩ = (⟨27848640673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1813,by decide⟩ = (⟨31477,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1813_0_0j0
  · exact n1813_0_0j1
  · exact n1813_0_0j2
  · exact n1813_0_0j3
  · exact n1813_0_0j4
  · exact n1813_0_0j5
  · exact n1813_0_0j6
  · exact n1813_0_0j7
  · exact n1813_0_0j8
  · exact n1813_0_0j9
  · exact n1813_0_0j10
private theorem n1814_0_0j0 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t0
private theorem n1814_0_0j1 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t1
private theorem n1814_0_0j2 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t2
private theorem n1814_0_0j3 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t3
private theorem n1814_0_0j5 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t5
private theorem n1814_0_0j6 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1814_0_0v (fun _ => activeSpan122) n1814_0_0t6
private theorem n1814_0_0j7 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t7
private theorem n1814_0_0j8 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t8
private theorem n1814_0_0j9 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1814_0_0v (by simp) n1814_0_0t9
private theorem n1814_0_0j4 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1814_valid endpointValue1815_valid endpointPass1814_4
private theorem n1814_0_0j10 : SpanFeatureComponent (atomOwner ⟨1814,by decide⟩) 122 (⟨31477,51200,by decide,by decide⟩ : ℚ) (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1814_valid endpointValue1815_valid endpointPass1814_10
theorem atomReplay1814 : Numerics.SpanFeatureBounds (atomOwner ⟨1814,by decide⟩) (atomSpan ⟨1814,by decide⟩) (atomLeft ⟨1814,by decide⟩) (atomRight ⟨1814,by decide⟩) := by
  have hs : atomSpan ⟨1814,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1814,by decide⟩ = (⟨31477,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1814,by decide⟩ = (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1814_0_0j0
  · exact n1814_0_0j1
  · exact n1814_0_0j2
  · exact n1814_0_0j3
  · exact n1814_0_0j4
  · exact n1814_0_0j5
  · exact n1814_0_0j6
  · exact n1814_0_0j7
  · exact n1814_0_0j8
  · exact n1814_0_0j9
  · exact n1814_0_0j10
private theorem n1815_0_0j0 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t0
private theorem n1815_0_0j1 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t1
private theorem n1815_0_0j2 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t2
private theorem n1815_0_0j3 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t3
private theorem n1815_0_0j5 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t5
private theorem n1815_0_0j6 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1815_0_0v (fun _ => activeSpan122) n1815_0_0t6
private theorem n1815_0_0j7 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t7
private theorem n1815_0_0j8 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t8
private theorem n1815_0_0j9 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1815_0_0v (by simp) n1815_0_0t9
private theorem n1815_0_0j4 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1815_valid endpointValue1816_valid endpointPass1815_4
private theorem n1815_0_0j10 : SpanFeatureComponent (atomOwner ⟨1815,by decide⟩) 122 (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1815_valid endpointValue1816_valid endpointPass1815_10
theorem atomReplay1815 : Numerics.SpanFeatureBounds (atomOwner ⟨1815,by decide⟩) (atomSpan ⟨1815,by decide⟩) (atomLeft ⟨1815,by decide⟩) (atomRight ⟨1815,by decide⟩) := by
  have hs : atomSpan ⟨1815,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1815,by decide⟩ = (⟨27849027743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1815,by decide⟩ = (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1815_0_0j0
  · exact n1815_0_0j1
  · exact n1815_0_0j2
  · exact n1815_0_0j3
  · exact n1815_0_0j4
  · exact n1815_0_0j5
  · exact n1815_0_0j6
  · exact n1815_0_0j7
  · exact n1815_0_0j8
  · exact n1815_0_0j9
  · exact n1815_0_0j10
private theorem n1816_0_0j0 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t0
private theorem n1816_0_0j1 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t1
private theorem n1816_0_0j2 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t2
private theorem n1816_0_0j3 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t3
private theorem n1816_0_0j5 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t5
private theorem n1816_0_0j6 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1816_0_0v (fun _ => activeSpan122) n1816_0_0t6
private theorem n1816_0_0j7 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t7
private theorem n1816_0_0j8 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t8
private theorem n1816_0_0j9 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1816_0_0v (by simp) n1816_0_0t9
private theorem n1816_0_0j4 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1816_valid endpointValue1817_valid endpointPass1816_4
private theorem n1816_0_0j10 : SpanFeatureComponent (atomOwner ⟨1816,by decide⟩) 122 (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1816_valid endpointValue1817_valid endpointPass1816_10
theorem atomReplay1816 : Numerics.SpanFeatureBounds (atomOwner ⟨1816,by decide⟩) (atomSpan ⟨1816,by decide⟩) (atomLeft ⟨1816,by decide⟩) (atomRight ⟨1816,by decide⟩) := by
  have hs : atomSpan ⟨1816,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1816,by decide⟩ = (⟨696230467,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1816,by decide⟩ = (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1816_0_0j0
  · exact n1816_0_0j1
  · exact n1816_0_0j2
  · exact n1816_0_0j3
  · exact n1816_0_0j4
  · exact n1816_0_0j5
  · exact n1816_0_0j6
  · exact n1816_0_0j7
  · exact n1816_0_0j8
  · exact n1816_0_0j9
  · exact n1816_0_0j10
private theorem n1817_0_0j0 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t0
private theorem n1817_0_0j1 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t1
private theorem n1817_0_0j2 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t2
private theorem n1817_0_0j3 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t3
private theorem n1817_0_0j5 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t5
private theorem n1817_0_0j6 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1817_0_0v (fun _ => activeSpan122) n1817_0_0t6
private theorem n1817_0_0j7 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t7
private theorem n1817_0_0j8 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t8
private theorem n1817_0_0j9 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1817_0_0v (by simp) n1817_0_0t9
private theorem n1817_0_0j4 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1817_valid endpointValue1818_valid endpointPass1817_4
private theorem n1817_0_0j10 : SpanFeatureComponent (atomOwner ⟨1817,by decide⟩) 122 (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) (⟨435149927,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1817_valid endpointValue1818_valid endpointPass1817_10
theorem atomReplay1817 : Numerics.SpanFeatureBounds (atomOwner ⟨1817,by decide⟩) (atomSpan ⟨1817,by decide⟩) (atomLeft ⟨1817,by decide⟩) (atomRight ⟨1817,by decide⟩) := by
  have hs : atomSpan ⟨1817,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1817,by decide⟩ = (⟨1031459551,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1817,by decide⟩ = (⟨435149927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1817_0_0j0
  · exact n1817_0_0j1
  · exact n1817_0_0j2
  · exact n1817_0_0j3
  · exact n1817_0_0j4
  · exact n1817_0_0j5
  · exact n1817_0_0j6
  · exact n1817_0_0j7
  · exact n1817_0_0j8
  · exact n1817_0_0j9
  · exact n1817_0_0j10
private theorem n1818_0_0j0 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t0
private theorem n1818_0_0j1 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t1
private theorem n1818_0_0j2 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t2
private theorem n1818_0_0j3 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t3
private theorem n1818_0_0j5 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t5
private theorem n1818_0_0j6 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1818_0_0v (fun _ => activeSpan122) n1818_0_0t6
private theorem n1818_0_0j7 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t7
private theorem n1818_0_0j8 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t8
private theorem n1818_0_0j9 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1818_0_0v (by simp) n1818_0_0t9
private theorem n1818_0_0j4 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1818_valid endpointValue1819_valid endpointPass1818_4
private theorem n1818_0_0j10 : SpanFeatureComponent (atomOwner ⟨1818,by decide⟩) 122 (⟨435149927,707788800,by decide,by decide⟩ : ℚ) (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1818_valid endpointValue1819_valid endpointPass1818_10
theorem atomReplay1818 : Numerics.SpanFeatureBounds (atomOwner ⟨1818,by decide⟩) (atomSpan ⟨1818,by decide⟩) (atomLeft ⟨1818,by decide⟩) (atomRight ⟨1818,by decide⟩) := by
  have hs : atomSpan ⟨1818,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1818,by decide⟩ = (⟨435149927,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1818,by decide⟩ = (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1818_0_0j0
  · exact n1818_0_0j1
  · exact n1818_0_0j2
  · exact n1818_0_0j3
  · exact n1818_0_0j4
  · exact n1818_0_0j5
  · exact n1818_0_0j6
  · exact n1818_0_0j7
  · exact n1818_0_0j8
  · exact n1818_0_0j9
  · exact n1818_0_0j10
private theorem n1819_0_0j0 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t0
private theorem n1819_0_0j1 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t1
private theorem n1819_0_0j2 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t2
private theorem n1819_0_0j3 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t3
private theorem n1819_0_0j5 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t5
private theorem n1819_0_0j6 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1819_0_0v (fun _ => activeSpan122) n1819_0_0t6
private theorem n1819_0_0j7 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t7
private theorem n1819_0_0j8 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t8
private theorem n1819_0_0j9 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1819_0_0v (by simp) n1819_0_0t9
private theorem n1819_0_0j4 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1819_valid endpointValue1820_valid endpointPass1819_4
private theorem n1819_0_0j10 : SpanFeatureComponent (atomOwner ⟨1819,by decide⟩) 122 (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) (⟨128935023,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1819_valid endpointValue1820_valid endpointPass1819_10
theorem atomReplay1819 : Numerics.SpanFeatureBounds (atomOwner ⟨1819,by decide⟩) (atomSpan ⟨1819,by decide⟩) (atomLeft ⟨1819,by decide⟩) (atomRight ⟨1819,by decide⟩) := by
  have hs : atomSpan ⟨1819,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1819,by decide⟩ = (⟨27849781027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1819,by decide⟩ = (⟨128935023,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1819_0_0j0
  · exact n1819_0_0j1
  · exact n1819_0_0j2
  · exact n1819_0_0j3
  · exact n1819_0_0j4
  · exact n1819_0_0j5
  · exact n1819_0_0j6
  · exact n1819_0_0j7
  · exact n1819_0_0j8
  · exact n1819_0_0j9
  · exact n1819_0_0j10
private theorem n1820_0_0j0 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t0
private theorem n1820_0_0j1 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t1
private theorem n1820_0_0j2 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t2
private theorem n1820_0_0j3 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t3
private theorem n1820_0_0j5 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t5
private theorem n1820_0_0j6 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1820_0_0v (fun _ => activeSpan122) n1820_0_0t6
private theorem n1820_0_0j7 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t7
private theorem n1820_0_0j8 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t8
private theorem n1820_0_0j9 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1820_0_0v (by simp) n1820_0_0t9
private theorem n1820_0_0j4 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1820_valid endpointValue1821_valid endpointPass1820_4
private theorem n1820_0_0j10 : SpanFeatureComponent (atomOwner ⟨1820,by decide⟩) 122 (⟨128935023,209715200,by decide,by decide⟩ : ℚ) (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1820_valid endpointValue1821_valid endpointPass1820_10
theorem atomReplay1820 : Numerics.SpanFeatureBounds (atomOwner ⟨1820,by decide⟩) (atomSpan ⟨1820,by decide⟩) (atomLeft ⟨1820,by decide⟩) (atomRight ⟨1820,by decide⟩) := by
  have hs : atomSpan ⟨1820,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1820,by decide⟩ = (⟨128935023,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1820,by decide⟩ = (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1820_0_0j0
  · exact n1820_0_0j1
  · exact n1820_0_0j2
  · exact n1820_0_0j3
  · exact n1820_0_0j4
  · exact n1820_0_0j5
  · exact n1820_0_0j6
  · exact n1820_0_0j7
  · exact n1820_0_0j8
  · exact n1820_0_0j9
  · exact n1820_0_0j10
private theorem n1821_0_0j0 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t0
private theorem n1821_0_0j1 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t1
private theorem n1821_0_0j2 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t2
private theorem n1821_0_0j3 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t3
private theorem n1821_0_0j5 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t5
private theorem n1821_0_0j6 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1821_0_0v (fun _ => activeSpan122) n1821_0_0t6
private theorem n1821_0_0j7 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t7
private theorem n1821_0_0j8 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t8
private theorem n1821_0_0j9 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1821_0_0v (by simp) n1821_0_0t9
private theorem n1821_0_0j4 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1821_valid endpointValue1822_valid endpointPass1821_4
private theorem n1821_0_0j10 : SpanFeatureComponent (atomOwner ⟨1821,by decide⟩) 122 (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) (⟨54395171,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1821_valid endpointValue1822_valid endpointPass1821_10
theorem atomReplay1821 : Numerics.SpanFeatureBounds (atomOwner ⟨1821,by decide⟩) (atomSpan ⟨1821,by decide⟩) (atomLeft ⟨1821,by decide⟩) (atomRight ⟨1821,by decide⟩) := by
  have hs : atomSpan ⟨1821,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1821,by decide⟩ = (⟨5570029429,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1821,by decide⟩ = (⟨54395171,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1821_0_0j0
  · exact n1821_0_0j1
  · exact n1821_0_0j2
  · exact n1821_0_0j3
  · exact n1821_0_0j4
  · exact n1821_0_0j5
  · exact n1821_0_0j6
  · exact n1821_0_0j7
  · exact n1821_0_0j8
  · exact n1821_0_0j9
  · exact n1821_0_0j10
private theorem n1822_0_0j0 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t0
private theorem n1822_0_0j1 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t1
private theorem n1822_0_0j2 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t2
private theorem n1822_0_0j3 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t3
private theorem n1822_0_0j5 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t5
private theorem n1822_0_0j6 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1822_0_0v (fun _ => activeSpan122) n1822_0_0t6
private theorem n1822_0_0j7 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t7
private theorem n1822_0_0j8 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t8
private theorem n1822_0_0j9 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1822_0_0v (by simp) n1822_0_0t9
private theorem n1822_0_0j4 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1822_valid endpointValue1823_valid endpointPass1822_4
private theorem n1822_0_0j10 : SpanFeatureComponent (atomOwner ⟨1822,by decide⟩) 122 (⟨54395171,88473600,by decide,by decide⟩ : ℚ) (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1822_valid endpointValue1823_valid endpointPass1822_10
theorem atomReplay1822 : Numerics.SpanFeatureBounds (atomOwner ⟨1822,by decide⟩) (atomSpan ⟨1822,by decide⟩) (atomLeft ⟨1822,by decide⟩) (atomRight ⟨1822,by decide⟩) := by
  have hs : atomSpan ⟨1822,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1822,by decide⟩ = (⟨54395171,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1822,by decide⟩ = (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1822_0_0j0
  · exact n1822_0_0j1
  · exact n1822_0_0j2
  · exact n1822_0_0j3
  · exact n1822_0_0j4
  · exact n1822_0_0j5
  · exact n1822_0_0j6
  · exact n1822_0_0j7
  · exact n1822_0_0j8
  · exact n1822_0_0j9
  · exact n1822_0_0j10
private theorem n1823_0_0j0 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t0
private theorem n1823_0_0j1 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t1
private theorem n1823_0_0j2 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t2
private theorem n1823_0_0j3 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t3
private theorem n1823_0_0j5 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t5
private theorem n1823_0_0j6 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1823_0_0v (fun _ => activeSpan122) n1823_0_0t6
private theorem n1823_0_0j7 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t7
private theorem n1823_0_0j8 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t8
private theorem n1823_0_0j9 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1823_0_0v (by simp) n1823_0_0t9
private theorem n1823_0_0j4 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1823_valid endpointValue1824_valid endpointPass1823_4
private theorem n1823_0_0j10 : SpanFeatureComponent (atomOwner ⟨1823,by decide⟩) 122 (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1823_valid endpointValue1824_valid endpointPass1823_10
theorem atomReplay1823 : Numerics.SpanFeatureBounds (atomOwner ⟨1823,by decide⟩) (atomSpan ⟨1823,by decide⟩) (atomLeft ⟨1823,by decide⟩) (atomRight ⟨1823,by decide⟩) := by
  have hs : atomSpan ⟨1823,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1823,by decide⟩ = (⟨1031500229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1823,by decide⟩ = (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1823_0_0j0
  · exact n1823_0_0j1
  · exact n1823_0_0j2
  · exact n1823_0_0j3
  · exact n1823_0_0j4
  · exact n1823_0_0j5
  · exact n1823_0_0j6
  · exact n1823_0_0j7
  · exact n1823_0_0j8
  · exact n1823_0_0j9
  · exact n1823_0_0j10

theorem replayPart56 : CoversIndices AtomReplayed 1792 1824 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1792 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1792
  · intro h
    exact atomReplay1793
  · intro h
    exact atomReplay1794
  · intro h
    exact atomReplay1795
  · intro h
    exact atomReplay1796
  · intro h
    exact atomReplay1797
  · intro h
    exact atomReplay1798
  · intro h
    exact atomReplay1799
  · intro h
    exact atomReplay1800
  · intro h
    exact atomReplay1801
  · intro h
    exact atomReplay1802
  · intro h
    exact atomReplay1803
  · intro h
    exact atomReplay1804
  · intro h
    exact atomReplay1805
  · intro h
    exact atomReplay1806
  · intro h
    exact atomReplay1807
  · intro h
    exact atomReplay1808
  · intro h
    exact atomReplay1809
  · intro h
    exact atomReplay1810
  · intro h
    exact atomReplay1811
  · intro h
    exact atomReplay1812
  · intro h
    exact atomReplay1813
  · intro h
    exact atomReplay1814
  · intro h
    exact atomReplay1815
  · intro h
    exact atomReplay1816
  · intro h
    exact atomReplay1817
  · intro h
    exact atomReplay1818
  · intro h
    exact atomReplay1819
  · intro h
    exact atomReplay1820
  · intro h
    exact atomReplay1821
  · intro h
    exact atomReplay1822
  · intro h
    exact atomReplay1823
end Frankl.CertificateFeature
