import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part057
import Frankl.CertificateFeatureReplay.Part055
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1824_0_0j0 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t0
private theorem n1824_0_0j1 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t1
private theorem n1824_0_0j2 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t2
private theorem n1824_0_0j3 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t3
private theorem n1824_0_0j5 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t5
private theorem n1824_0_0j6 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1824_0_0v (fun _ => activeSpan122) n1824_0_0t6
private theorem n1824_0_0j7 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t7
private theorem n1824_0_0j8 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t8
private theorem n1824_0_0j9 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1824_0_0v (by simp) n1824_0_0t9
private theorem n1824_0_0j4 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1824_valid endpointValue1825_valid endpointPass1824_4
private theorem n1824_0_0j10 : SpanFeatureComponent (atomOwner ⟨1824,by decide⟩) 122 (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1824_valid endpointValue1825_valid endpointPass1824_10
theorem atomReplay1824 : Numerics.SpanFeatureBounds (atomOwner ⟨1824,by decide⟩) (atomSpan ⟨1824,by decide⟩) (atomLeft ⟨1824,by decide⟩) (atomRight ⟨1824,by decide⟩) := by
  have hs : atomSpan ⟨1824,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1824,by decide⟩ = (⟨3481335379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1824,by decide⟩ = (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1824_0_0j0
  · exact n1824_0_0j1
  · exact n1824_0_0j2
  · exact n1824_0_0j3
  · exact n1824_0_0j4
  · exact n1824_0_0j5
  · exact n1824_0_0j6
  · exact n1824_0_0j7
  · exact n1824_0_0j8
  · exact n1824_0_0j9
  · exact n1824_0_0j10
private theorem n1825_0_0j0 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t0
private theorem n1825_0_0j1 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t1
private theorem n1825_0_0j2 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t2
private theorem n1825_0_0j3 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t3
private theorem n1825_0_0j5 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t5
private theorem n1825_0_0j6 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1825_0_0v (fun _ => activeSpan122) n1825_0_0t6
private theorem n1825_0_0j7 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t7
private theorem n1825_0_0j8 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t8
private theorem n1825_0_0j9 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1825_0_0v (by simp) n1825_0_0t9
private theorem n1825_0_0j4 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1825_valid endpointValue1826_valid endpointPass1825_4
private theorem n1825_0_0j10 : SpanFeatureComponent (atomOwner ⟨1825,by decide⟩) 122 (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) (⟨3223499,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1825_valid endpointValue1826_valid endpointPass1825_10
theorem atomReplay1825 : Numerics.SpanFeatureBounds (atomOwner ⟨1825,by decide⟩) (atomSpan ⟨1825,by decide⟩) (atomLeft ⟨1825,by decide⟩) (atomRight ⟨1825,by decide⟩) := by
  have hs : atomSpan ⟨1825,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1825,by decide⟩ = (⟨27850858093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1825,by decide⟩ = (⟨3223499,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1825_0_0j0
  · exact n1825_0_0j1
  · exact n1825_0_0j2
  · exact n1825_0_0j3
  · exact n1825_0_0j4
  · exact n1825_0_0j5
  · exact n1825_0_0j6
  · exact n1825_0_0j7
  · exact n1825_0_0j8
  · exact n1825_0_0j9
  · exact n1825_0_0j10
private theorem n1826_0_0j0 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t0
private theorem n1826_0_0j1 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t1
private theorem n1826_0_0j2 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t2
private theorem n1826_0_0j3 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t3
private theorem n1826_0_0j5 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t5
private theorem n1826_0_0j6 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1826_0_0v (fun _ => activeSpan122) n1826_0_0t6
private theorem n1826_0_0j7 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t7
private theorem n1826_0_0j8 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t8
private theorem n1826_0_0j9 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1826_0_0v (by simp) n1826_0_0t9
private theorem n1826_0_0j4 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1826_valid endpointValue1827_valid endpointPass1826_4
private theorem n1826_0_0j10 : SpanFeatureComponent (atomOwner ⟨1826,by decide⟩) 122 (⟨3223499,5242880,by decide,by decide⟩ : ℚ) (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1826_valid endpointValue1827_valid endpointPass1826_10
theorem atomReplay1826 : Numerics.SpanFeatureBounds (atomOwner ⟨1826,by decide⟩) (atomSpan ⟨1826,by decide⟩) (atomLeft ⟨1826,by decide⟩) (atomRight ⟨1826,by decide⟩) := by
  have hs : atomSpan ⟨1826,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1826,by decide⟩ = (⟨3223499,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1826,by decide⟩ = (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1826_0_0j0
  · exact n1826_0_0j1
  · exact n1826_0_0j2
  · exact n1826_0_0j3
  · exact n1826_0_0j4
  · exact n1826_0_0j5
  · exact n1826_0_0j6
  · exact n1826_0_0j7
  · exact n1826_0_0j8
  · exact n1826_0_0j9
  · exact n1826_0_0j10
private theorem n1827_0_0j0 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t0
private theorem n1827_0_0j1 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t1
private theorem n1827_0_0j2 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t2
private theorem n1827_0_0j3 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t3
private theorem n1827_0_0j5 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t5
private theorem n1827_0_0j6 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1827_0_0v (fun _ => activeSpan122) n1827_0_0t6
private theorem n1827_0_0j7 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t7
private theorem n1827_0_0j8 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t8
private theorem n1827_0_0j9 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1827_0_0v (by simp) n1827_0_0t9
private theorem n1827_0_0j4 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1827_valid endpointValue1828_valid endpointPass1827_4
private theorem n1827_0_0j10 : SpanFeatureComponent (atomOwner ⟨1827,by decide⟩) 122 (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1827_valid endpointValue1828_valid endpointPass1827_10
theorem atomReplay1827 : Numerics.SpanFeatureBounds (atomOwner ⟨1827,by decide⟩) (atomSpan ⟨1827,by decide⟩) (atomLeft ⟨1827,by decide⟩) (atomRight ⟨1827,by decide⟩) := by
  have hs : atomSpan ⟨1827,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1827,by decide⟩ = (⟨27851202827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1827,by decide⟩ = (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1827_0_0j0
  · exact n1827_0_0j1
  · exact n1827_0_0j2
  · exact n1827_0_0j3
  · exact n1827_0_0j4
  · exact n1827_0_0j5
  · exact n1827_0_0j6
  · exact n1827_0_0j7
  · exact n1827_0_0j8
  · exact n1827_0_0j9
  · exact n1827_0_0j10
private theorem n1828_0_0j0 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t0
private theorem n1828_0_0j1 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t1
private theorem n1828_0_0j2 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t2
private theorem n1828_0_0j3 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t3
private theorem n1828_0_0j5 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t5
private theorem n1828_0_0j6 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1828_0_0v (fun _ => activeSpan122) n1828_0_0t6
private theorem n1828_0_0j7 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t7
private theorem n1828_0_0j8 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t8
private theorem n1828_0_0j9 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1828_0_0v (by simp) n1828_0_0t9
private theorem n1828_0_0j4 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1828_valid endpointValue1829_valid endpointPass1828_4
private theorem n1828_0_0j10 : SpanFeatureComponent (atomOwner ⟨1828,by decide⟩) 122 (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1828_valid endpointValue1829_valid endpointPass1828_10
theorem atomReplay1828 : Numerics.SpanFeatureBounds (atomOwner ⟨1828,by decide⟩) (atomSpan ⟨1828,by decide⟩) (atomLeft ⟨1828,by decide⟩) (atomRight ⟨1828,by decide⟩) := by
  have hs : atomSpan ⟨1828,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1828,by decide⟩ = (⟨3481421561,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1828,by decide⟩ = (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1828_0_0j0
  · exact n1828_0_0j1
  · exact n1828_0_0j2
  · exact n1828_0_0j3
  · exact n1828_0_0j4
  · exact n1828_0_0j5
  · exact n1828_0_0j6
  · exact n1828_0_0j7
  · exact n1828_0_0j8
  · exact n1828_0_0j9
  · exact n1828_0_0j10
private theorem n1829_0_0j0 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t0
private theorem n1829_0_0j1 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t1
private theorem n1829_0_0j2 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t2
private theorem n1829_0_0j3 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t3
private theorem n1829_0_0j5 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t5
private theorem n1829_0_0j6 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1829_0_0v (fun _ => activeSpan122) n1829_0_0t6
private theorem n1829_0_0j7 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t7
private theorem n1829_0_0j8 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t8
private theorem n1829_0_0j9 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1829_0_0v (by simp) n1829_0_0t9
private theorem n1829_0_0j4 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1829_valid endpointValue1830_valid endpointPass1829_4
private theorem n1829_0_0j10 : SpanFeatureComponent (atomOwner ⟨1829,by decide⟩) 122 (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) (⟨6799733,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1829_valid endpointValue1830_valid endpointPass1829_10
theorem atomReplay1829 : Numerics.SpanFeatureBounds (atomOwner ⟨1829,by decide⟩) (atomSpan ⟨1829,by decide⟩) (atomLeft ⟨1829,by decide⟩) (atomRight ⟨1829,by decide⟩) := by
  have hs : atomSpan ⟨1829,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1829,by decide⟩ = (⟨1031538531,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1829,by decide⟩ = (⟨6799733,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1829_0_0j0
  · exact n1829_0_0j1
  · exact n1829_0_0j2
  · exact n1829_0_0j3
  · exact n1829_0_0j4
  · exact n1829_0_0j5
  · exact n1829_0_0j6
  · exact n1829_0_0j7
  · exact n1829_0_0j8
  · exact n1829_0_0j9
  · exact n1829_0_0j10
private theorem n1830_0_0j0 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t0
private theorem n1830_0_0j1 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t1
private theorem n1830_0_0j2 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t2
private theorem n1830_0_0j3 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t3
private theorem n1830_0_0j5 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t5
private theorem n1830_0_0j6 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1830_0_0v (fun _ => activeSpan122) n1830_0_0t6
private theorem n1830_0_0j7 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t7
private theorem n1830_0_0j8 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t8
private theorem n1830_0_0j9 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1830_0_0v (by simp) n1830_0_0t9
private theorem n1830_0_0j4 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1830_valid endpointValue1831_valid endpointPass1830_4
private theorem n1830_0_0j10 : SpanFeatureComponent (atomOwner ⟨1830,by decide⟩) 122 (⟨6799733,11059200,by decide,by decide⟩ : ℚ) (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1830_valid endpointValue1831_valid endpointPass1830_10
theorem atomReplay1830 : Numerics.SpanFeatureBounds (atomOwner ⟨1830,by decide⟩) (atomSpan ⟨1830,by decide⟩) (atomLeft ⟨1830,by decide⟩) (atomRight ⟨1830,by decide⟩) := by
  have hs : atomSpan ⟨1830,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1830,by decide⟩ = (⟨6799733,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1830,by decide⟩ = (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1830_0_0j0
  · exact n1830_0_0j1
  · exact n1830_0_0j2
  · exact n1830_0_0j3
  · exact n1830_0_0j4
  · exact n1830_0_0j5
  · exact n1830_0_0j6
  · exact n1830_0_0j7
  · exact n1830_0_0j8
  · exact n1830_0_0j9
  · exact n1830_0_0j10
private theorem n1831_0_0j0 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t0
private theorem n1831_0_0j1 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t1
private theorem n1831_0_0j2 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t2
private theorem n1831_0_0j3 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t3
private theorem n1831_0_0j5 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t5
private theorem n1831_0_0j6 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1831_0_0v (fun _ => activeSpan122) n1831_0_0t6
private theorem n1831_0_0j7 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t7
private theorem n1831_0_0j8 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t8
private theorem n1831_0_0j9 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1831_0_0v (by simp) n1831_0_0t9
private theorem n1831_0_0j4 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1831_valid endpointValue1832_valid endpointPass1831_4
private theorem n1831_0_0j10 : SpanFeatureComponent (atomOwner ⟨1831,by decide⟩) 122 (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) (⟨128944597,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1831_valid endpointValue1832_valid endpointPass1831_10
theorem atomReplay1831 : Numerics.SpanFeatureBounds (atomOwner ⟨1831,by decide⟩) (atomSpan ⟨1831,by decide⟩) (atomLeft ⟨1831,by decide⟩) (atomRight ⟨1831,by decide⟩) := by
  have hs : atomSpan ⟨1831,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1831,by decide⟩ = (⟨1114074823,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1831,by decide⟩ = (⟨128944597,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1831_0_0j0
  · exact n1831_0_0j1
  · exact n1831_0_0j2
  · exact n1831_0_0j3
  · exact n1831_0_0j4
  · exact n1831_0_0j5
  · exact n1831_0_0j6
  · exact n1831_0_0j7
  · exact n1831_0_0j8
  · exact n1831_0_0j9
  · exact n1831_0_0j10
private theorem n1832_0_0j0 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t0
private theorem n1832_0_0j1 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t1
private theorem n1832_0_0j2 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t2
private theorem n1832_0_0j3 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t3
private theorem n1832_0_0j5 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t5
private theorem n1832_0_0j6 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1832_0_0v (fun _ => activeSpan122) n1832_0_0t6
private theorem n1832_0_0j7 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t7
private theorem n1832_0_0j8 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t8
private theorem n1832_0_0j9 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1832_0_0v (by simp) n1832_0_0t9
private theorem n1832_0_0j4 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1832_valid endpointValue1833_valid endpointPass1832_4
private theorem n1832_0_0j10 : SpanFeatureComponent (atomOwner ⟨1832,by decide⟩) 122 (⟨128944597,209715200,by decide,by decide⟩ : ℚ) (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1832_valid endpointValue1833_valid endpointPass1832_10
theorem atomReplay1832 : Numerics.SpanFeatureBounds (atomOwner ⟨1832,by decide⟩) (atomSpan ⟨1832,by decide⟩) (atomLeft ⟨1832,by decide⟩) (atomRight ⟨1832,by decide⟩) := by
  have hs : atomSpan ⟨1832,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1832,by decide⟩ = (⟨128944597,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1832,by decide⟩ = (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1832_0_0j0
  · exact n1832_0_0j1
  · exact n1832_0_0j2
  · exact n1832_0_0j3
  · exact n1832_0_0j4
  · exact n1832_0_0j5
  · exact n1832_0_0j6
  · exact n1832_0_0j7
  · exact n1832_0_0j8
  · exact n1832_0_0j9
  · exact n1832_0_0j10
private theorem n1833_0_0j0 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t0
private theorem n1833_0_0j1 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t1
private theorem n1833_0_0j2 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t2
private theorem n1833_0_0j3 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t3
private theorem n1833_0_0j5 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t5
private theorem n1833_0_0j6 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1833_0_0v (fun _ => activeSpan122) n1833_0_0t6
private theorem n1833_0_0j7 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t7
private theorem n1833_0_0j8 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t8
private theorem n1833_0_0j9 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1833_0_0v (by simp) n1833_0_0t9
private theorem n1833_0_0j4 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1833_valid endpointValue1834_valid endpointPass1833_4
private theorem n1833_0_0j10 : SpanFeatureComponent (atomOwner ⟨1833,by decide⟩) 122 (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) (⟨435193003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1833_valid endpointValue1834_valid endpointPass1833_10
theorem atomReplay1833 : Numerics.SpanFeatureBounds (atomOwner ⟨1833,by decide⟩) (atomSpan ⟨1833,by decide⟩) (atomLeft ⟨1833,by decide⟩) (atomRight ⟨1833,by decide⟩) := by
  have hs : atomSpan ⟨1833,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1833,by decide⟩ = (⟨27852193493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1833,by decide⟩ = (⟨435193003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1833_0_0j0
  · exact n1833_0_0j1
  · exact n1833_0_0j2
  · exact n1833_0_0j3
  · exact n1833_0_0j4
  · exact n1833_0_0j5
  · exact n1833_0_0j6
  · exact n1833_0_0j7
  · exact n1833_0_0j8
  · exact n1833_0_0j9
  · exact n1833_0_0j10
private theorem n1834_0_0j0 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t0
private theorem n1834_0_0j1 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t1
private theorem n1834_0_0j2 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t2
private theorem n1834_0_0j3 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t3
private theorem n1834_0_0j5 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t5
private theorem n1834_0_0j6 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1834_0_0v (fun _ => activeSpan122) n1834_0_0t6
private theorem n1834_0_0j7 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t7
private theorem n1834_0_0j8 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t8
private theorem n1834_0_0j9 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1834_0_0v (by simp) n1834_0_0t9
private theorem n1834_0_0j4 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1834_valid endpointValue1835_valid endpointPass1834_4
private theorem n1834_0_0j10 : SpanFeatureComponent (atomOwner ⟨1834,by decide⟩) 122 (⟨435193003,707788800,by decide,by decide⟩ : ℚ) (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1834_valid endpointValue1835_valid endpointPass1834_10
theorem atomReplay1834 : Numerics.SpanFeatureBounds (atomOwner ⟨1834,by decide⟩) (atomSpan ⟨1834,by decide⟩) (atomLeft ⟨1834,by decide⟩) (atomRight ⟨1834,by decide⟩) := by
  have hs : atomSpan ⟨1834,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1834,by decide⟩ = (⟨435193003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1834,by decide⟩ = (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1834_0_0j0
  · exact n1834_0_0j1
  · exact n1834_0_0j2
  · exact n1834_0_0j3
  · exact n1834_0_0j4
  · exact n1834_0_0j5
  · exact n1834_0_0j6
  · exact n1834_0_0j7
  · exact n1834_0_0j8
  · exact n1834_0_0j9
  · exact n1834_0_0j10
private theorem n1835_0_0j0 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t0
private theorem n1835_0_0j1 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t1
private theorem n1835_0_0j2 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t2
private theorem n1835_0_0j3 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t3
private theorem n1835_0_0j5 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t5
private theorem n1835_0_0j6 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1835_0_0v (fun _ => activeSpan122) n1835_0_0t6
private theorem n1835_0_0j7 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t7
private theorem n1835_0_0j8 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t8
private theorem n1835_0_0j9 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1835_0_0v (by simp) n1835_0_0t9
private theorem n1835_0_0j4 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1835_valid endpointValue1836_valid endpointPass1835_4
private theorem n1835_0_0j10 : SpanFeatureComponent (atomOwner ⟨1835,by decide⟩) 122 (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1835_valid endpointValue1836_valid endpointPass1835_10
theorem atomReplay1835 : Numerics.SpanFeatureBounds (atomOwner ⟨1835,by decide⟩) (atomSpan ⟨1835,by decide⟩) (atomLeft ⟨1835,by decide⟩) (atomRight ⟨1835,by decide⟩) := by
  have hs : atomSpan ⟨1835,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1835,by decide⟩ = (⟨1031574409,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1835,by decide⟩ = (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1835_0_0j0
  · exact n1835_0_0j1
  · exact n1835_0_0j2
  · exact n1835_0_0j3
  · exact n1835_0_0j4
  · exact n1835_0_0j5
  · exact n1835_0_0j6
  · exact n1835_0_0j7
  · exact n1835_0_0j8
  · exact n1835_0_0j9
  · exact n1835_0_0j10
private theorem n1836_0_0j0 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t0
private theorem n1836_0_0j1 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t1
private theorem n1836_0_0j2 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t2
private theorem n1836_0_0j3 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t3
private theorem n1836_0_0j5 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t5
private theorem n1836_0_0j6 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1836_0_0v (fun _ => activeSpan122) n1836_0_0t6
private theorem n1836_0_0j7 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t7
private theorem n1836_0_0j8 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t8
private theorem n1836_0_0j9 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1836_0_0v (by simp) n1836_0_0t9
private theorem n1836_0_0j4 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1836_valid endpointValue1837_valid endpointPass1836_4
private theorem n1836_0_0j10 : SpanFeatureComponent (atomOwner ⟨1836,by decide⟩) 122 (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1836_valid endpointValue1837_valid endpointPass1836_10
theorem atomReplay1836 : Numerics.SpanFeatureBounds (atomOwner ⟨1836,by decide⟩) (atomSpan ⟨1836,by decide⟩) (atomLeft ⟨1836,by decide⟩) (atomRight ⟨1836,by decide⟩) := by
  have hs : atomSpan ⟨1836,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1836,by decide⟩ = (⟨696316601,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1836,by decide⟩ = (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1836_0_0j0
  · exact n1836_0_0j1
  · exact n1836_0_0j2
  · exact n1836_0_0j3
  · exact n1836_0_0j4
  · exact n1836_0_0j5
  · exact n1836_0_0j6
  · exact n1836_0_0j7
  · exact n1836_0_0j8
  · exact n1836_0_0j9
  · exact n1836_0_0j10
private theorem n1837_0_0j0 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t0
private theorem n1837_0_0j1 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t1
private theorem n1837_0_0j2 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t2
private theorem n1837_0_0j3 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t3
private theorem n1837_0_0j5 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t5
private theorem n1837_0_0j6 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1837_0_0v (fun _ => activeSpan122) n1837_0_0t6
private theorem n1837_0_0j7 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t7
private theorem n1837_0_0j8 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t8
private theorem n1837_0_0j9 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1837_0_0v (by simp) n1837_0_0t9
private theorem n1837_0_0j4 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1837_valid endpointValue1838_valid endpointPass1837_4
private theorem n1837_0_0j10 : SpanFeatureComponent (atomOwner ⟨1837,by decide⟩) 122 (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) (⟨2014827,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1837_valid endpointValue1838_valid endpointPass1837_10
theorem atomReplay1837 : Numerics.SpanFeatureBounds (atomOwner ⟨1837,by decide⟩) (atomSpan ⟨1837,by decide⟩) (atomLeft ⟨1837,by decide⟩) (atomRight ⟨1837,by decide⟩) := by
  have hs : atomSpan ⟨1837,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1837,by decide⟩ = (⟨27852817177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1837,by decide⟩ = (⟨2014827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1837_0_0j0
  · exact n1837_0_0j1
  · exact n1837_0_0j2
  · exact n1837_0_0j3
  · exact n1837_0_0j4
  · exact n1837_0_0j5
  · exact n1837_0_0j6
  · exact n1837_0_0j7
  · exact n1837_0_0j8
  · exact n1837_0_0j9
  · exact n1837_0_0j10
private theorem n1838_0_0j0 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t0
private theorem n1838_0_0j1 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t1
private theorem n1838_0_0j2 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t2
private theorem n1838_0_0j3 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t3
private theorem n1838_0_0j5 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t5
private theorem n1838_0_0j6 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1838_0_0v (fun _ => activeSpan122) n1838_0_0t6
private theorem n1838_0_0j7 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t7
private theorem n1838_0_0j8 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t8
private theorem n1838_0_0j9 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1838_0_0v (by simp) n1838_0_0t9
private theorem n1838_0_0j4 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1838_valid endpointValue1839_valid endpointPass1838_4
private theorem n1838_0_0j10 : SpanFeatureComponent (atomOwner ⟨1838,by decide⟩) 122 (⟨2014827,3276800,by decide,by decide⟩ : ℚ) (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1838_valid endpointValue1839_valid endpointPass1838_10
theorem atomReplay1838 : Numerics.SpanFeatureBounds (atomOwner ⟨1838,by decide⟩) (atomSpan ⟨1838,by decide⟩) (atomLeft ⟨1838,by decide⟩) (atomRight ⟨1838,by decide⟩) := by
  have hs : atomSpan ⟨1838,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1838,by decide⟩ = (⟨2014827,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1838,by decide⟩ = (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1838_0_0j0
  · exact n1838_0_0j1
  · exact n1838_0_0j2
  · exact n1838_0_0j3
  · exact n1838_0_0j4
  · exact n1838_0_0j5
  · exact n1838_0_0j6
  · exact n1838_0_0j7
  · exact n1838_0_0j8
  · exact n1838_0_0j9
  · exact n1838_0_0j10
private theorem n1839_0_0j0 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t0
private theorem n1839_0_0j1 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t1
private theorem n1839_0_0j2 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t2
private theorem n1839_0_0j3 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t3
private theorem n1839_0_0j5 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t5
private theorem n1839_0_0j6 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1839_0_0v (fun _ => activeSpan122) n1839_0_0t6
private theorem n1839_0_0j7 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t7
private theorem n1839_0_0j8 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t8
private theorem n1839_0_0j9 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1839_0_0v (by simp) n1839_0_0t9
private theorem n1839_0_0j4 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1839_valid endpointValue1840_valid endpointPass1839_4
private theorem n1839_0_0j10 : SpanFeatureComponent (atomOwner ⟨1839,by decide⟩) 122 (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1839_valid endpointValue1840_valid endpointPass1839_10
theorem atomReplay1839 : Numerics.SpanFeatureBounds (atomOwner ⟨1839,by decide⟩) (atomSpan ⟨1839,by decide⟩) (atomLeft ⟨1839,by decide⟩) (atomRight ⟨1839,by decide⟩) := by
  have hs : atomSpan ⟨1839,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1839,by decide⟩ = (⟨27853117847,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1839,by decide⟩ = (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1839_0_0j0
  · exact n1839_0_0j1
  · exact n1839_0_0j2
  · exact n1839_0_0j3
  · exact n1839_0_0j4
  · exact n1839_0_0j5
  · exact n1839_0_0j6
  · exact n1839_0_0j7
  · exact n1839_0_0j8
  · exact n1839_0_0j9
  · exact n1839_0_0j10
private theorem n1840_0_0j0 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t0
private theorem n1840_0_0j1 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t1
private theorem n1840_0_0j2 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t2
private theorem n1840_0_0j3 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t3
private theorem n1840_0_0j5 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t5
private theorem n1840_0_0j6 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1840_0_0v (fun _ => activeSpan122) n1840_0_0t6
private theorem n1840_0_0j7 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t7
private theorem n1840_0_0j8 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t8
private theorem n1840_0_0j9 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1840_0_0v (by simp) n1840_0_0t9
private theorem n1840_0_0j4 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1840_valid endpointValue1841_valid endpointPass1840_4
private theorem n1840_0_0j10 : SpanFeatureComponent (atomOwner ⟨1840,by decide⟩) 122 (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) (⟨206321563,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1840_valid endpointValue1841_valid endpointPass1840_10
theorem atomReplay1840 : Numerics.SpanFeatureBounds (atomOwner ⟨1840,by decide⟩) (atomSpan ⟨1840,by decide⟩) (atomLeft ⟨1840,by decide⟩) (atomRight ⟨1840,by decide⟩) := by
  have hs : atomSpan ⟨1840,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1840,by decide⟩ = (⟨3481658171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1840,by decide⟩ = (⟨206321563,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1840_0_0j0
  · exact n1840_0_0j1
  · exact n1840_0_0j2
  · exact n1840_0_0j3
  · exact n1840_0_0j4
  · exact n1840_0_0j5
  · exact n1840_0_0j6
  · exact n1840_0_0j7
  · exact n1840_0_0j8
  · exact n1840_0_0j9
  · exact n1840_0_0j10
private theorem n1841_0_0j0 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t0
private theorem n1841_0_0j1 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t1
private theorem n1841_0_0j2 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t2
private theorem n1841_0_0j3 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t3
private theorem n1841_0_0j5 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t5
private theorem n1841_0_0j6 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1841_0_0v (fun _ => activeSpan122) n1841_0_0t6
private theorem n1841_0_0j7 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t7
private theorem n1841_0_0j8 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t8
private theorem n1841_0_0j9 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1841_0_0v (by simp) n1841_0_0t9
private theorem n1841_0_0j4 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1841_valid endpointValue1842_valid endpointPass1841_4
private theorem n1841_0_0j10 : SpanFeatureComponent (atomOwner ⟨1841,by decide⟩) 122 (⟨206321563,335544320,by decide,by decide⟩ : ℚ) (⟨435211793,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1841_valid endpointValue1842_valid endpointPass1841_10
theorem atomReplay1841 : Numerics.SpanFeatureBounds (atomOwner ⟨1841,by decide⟩) (atomSpan ⟨1841,by decide⟩) (atomLeft ⟨1841,by decide⟩) (atomRight ⟨1841,by decide⟩) := by
  have hs : atomSpan ⟨1841,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1841,by decide⟩ = (⟨206321563,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1841,by decide⟩ = (⟨435211793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1841_0_0j0
  · exact n1841_0_0j1
  · exact n1841_0_0j2
  · exact n1841_0_0j3
  · exact n1841_0_0j4
  · exact n1841_0_0j5
  · exact n1841_0_0j6
  · exact n1841_0_0j7
  · exact n1841_0_0j8
  · exact n1841_0_0j9
  · exact n1841_0_0j10
private theorem n1842_0_0j0 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t0
private theorem n1842_0_0j1 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t1
private theorem n1842_0_0j2 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t2
private theorem n1842_0_0j3 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t3
private theorem n1842_0_0j5 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t5
private theorem n1842_0_0j6 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1842_0_0v (fun _ => activeSpan122) n1842_0_0t6
private theorem n1842_0_0j7 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t7
private theorem n1842_0_0j8 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t8
private theorem n1842_0_0j9 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1842_0_0v (by simp) n1842_0_0t9
private theorem n1842_0_0j4 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1842_valid endpointValue1843_valid endpointPass1842_4
private theorem n1842_0_0j10 : SpanFeatureComponent (atomOwner ⟨1842,by decide⟩) 122 (⟨435211793,707788800,by decide,by decide⟩ : ℚ) (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1842_valid endpointValue1843_valid endpointPass1842_10
theorem atomReplay1842 : Numerics.SpanFeatureBounds (atomOwner ⟨1842,by decide⟩) (atomSpan ⟨1842,by decide⟩) (atomLeft ⟨1842,by decide⟩) (atomRight ⟨1842,by decide⟩) := by
  have hs : atomSpan ⟨1842,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1842,by decide⟩ = (⟨435211793,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1842,by decide⟩ = (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1842_0_0j0
  · exact n1842_0_0j1
  · exact n1842_0_0j2
  · exact n1842_0_0j3
  · exact n1842_0_0j4
  · exact n1842_0_0j5
  · exact n1842_0_0j6
  · exact n1842_0_0j7
  · exact n1842_0_0j8
  · exact n1842_0_0j9
  · exact n1842_0_0j10
private theorem n1843_0_0j0 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t0
private theorem n1843_0_0j1 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t1
private theorem n1843_0_0j2 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t2
private theorem n1843_0_0j3 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t3
private theorem n1843_0_0j5 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t5
private theorem n1843_0_0j6 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1843_0_0v (fun _ => activeSpan122) n1843_0_0t6
private theorem n1843_0_0j7 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t7
private theorem n1843_0_0j8 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t8
private theorem n1843_0_0j9 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1843_0_0v (by simp) n1843_0_0t9
private theorem n1843_0_0j4 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1843_valid endpointValue1844_valid endpointPass1843_4
private theorem n1843_0_0j10 : SpanFeatureComponent (atomOwner ⟨1843,by decide⟩) 122 (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) (⟨128952947,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1843_valid endpointValue1844_valid endpointPass1843_10
theorem atomReplay1843 : Numerics.SpanFeatureBounds (atomOwner ⟨1843,by decide⟩) (atomSpan ⟨1843,by decide⟩) (atomLeft ⟨1843,by decide⟩) (atomRight ⟨1843,by decide⟩) := by
  have hs : atomSpan ⟨1843,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1843,by decide⟩ = (⟨27853696603,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1843,by decide⟩ = (⟨128952947,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1843_0_0j0
  · exact n1843_0_0j1
  · exact n1843_0_0j2
  · exact n1843_0_0j3
  · exact n1843_0_0j4
  · exact n1843_0_0j5
  · exact n1843_0_0j6
  · exact n1843_0_0j7
  · exact n1843_0_0j8
  · exact n1843_0_0j9
  · exact n1843_0_0j10
private theorem n1844_0_0j0 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t0
private theorem n1844_0_0j1 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t1
private theorem n1844_0_0j2 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t2
private theorem n1844_0_0j3 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t3
private theorem n1844_0_0j5 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t5
private theorem n1844_0_0j6 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1844_0_0v (fun _ => activeSpan122) n1844_0_0t6
private theorem n1844_0_0j7 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t7
private theorem n1844_0_0j8 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t8
private theorem n1844_0_0j9 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1844_0_0v (by simp) n1844_0_0t9
private theorem n1844_0_0j4 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1844_valid endpointValue1845_valid endpointPass1844_4
private theorem n1844_0_0j10 : SpanFeatureComponent (atomOwner ⟨1844,by decide⟩) 122 (⟨128952947,209715200,by decide,by decide⟩ : ℚ) (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1844_valid endpointValue1845_valid endpointPass1844_10
theorem atomReplay1844 : Numerics.SpanFeatureBounds (atomOwner ⟨1844,by decide⟩) (atomSpan ⟨1844,by decide⟩) (atomLeft ⟨1844,by decide⟩) (atomRight ⟨1844,by decide⟩) := by
  have hs : atomSpan ⟨1844,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1844,by decide⟩ = (⟨128952947,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1844,by decide⟩ = (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1844_0_0j0
  · exact n1844_0_0j1
  · exact n1844_0_0j2
  · exact n1844_0_0j3
  · exact n1844_0_0j4
  · exact n1844_0_0j5
  · exact n1844_0_0j6
  · exact n1844_0_0j7
  · exact n1844_0_0j8
  · exact n1844_0_0j9
  · exact n1844_0_0j10
private theorem n1845_0_0j0 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t0
private theorem n1845_0_0j1 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t1
private theorem n1845_0_0j2 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t2
private theorem n1845_0_0j3 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t3
private theorem n1845_0_0j5 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t5
private theorem n1845_0_0j6 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1845_0_0v (fun _ => activeSpan122) n1845_0_0t6
private theorem n1845_0_0j7 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t7
private theorem n1845_0_0j8 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t8
private theorem n1845_0_0j9 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1845_0_0v (by simp) n1845_0_0t9
private theorem n1845_0_0j4 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1845_valid endpointValue1846_valid endpointPass1845_4
private theorem n1845_0_0j10 : SpanFeatureComponent (atomOwner ⟨1845,by decide⟩) 122 (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) (⟨21251,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1845_valid endpointValue1846_valid endpointPass1845_10
theorem atomReplay1845 : Numerics.SpanFeatureBounds (atomOwner ⟨1845,by decide⟩) (atomSpan ⟨1845,by decide⟩) (atomLeft ⟨1845,by decide⟩) (atomRight ⟨1845,by decide⟩) := by
  have hs : atomSpan ⟨1845,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1845,by decide⟩ = (⟨27853974593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1845,by decide⟩ = (⟨21251,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1845_0_0j0
  · exact n1845_0_0j1
  · exact n1845_0_0j2
  · exact n1845_0_0j3
  · exact n1845_0_0j4
  · exact n1845_0_0j5
  · exact n1845_0_0j6
  · exact n1845_0_0j7
  · exact n1845_0_0j8
  · exact n1845_0_0j9
  · exact n1845_0_0j10
private theorem n1846_0_0j0 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t0
private theorem n1846_0_0j1 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t1
private theorem n1846_0_0j2 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t2
private theorem n1846_0_0j3 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t3
private theorem n1846_0_0j5 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t5
private theorem n1846_0_0j6 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1846_0_0v (fun _ => activeSpan122) n1846_0_0t6
private theorem n1846_0_0j7 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t7
private theorem n1846_0_0j8 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t8
private theorem n1846_0_0j9 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1846_0_0v (by simp) n1846_0_0t9
private theorem n1846_0_0j4 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1846_valid endpointValue1847_valid endpointPass1846_4
private theorem n1846_0_0j10 : SpanFeatureComponent (atomOwner ⟨1846,by decide⟩) 122 (⟨21251,34560,by decide,by decide⟩ : ℚ) (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1846_valid endpointValue1847_valid endpointPass1846_10
theorem atomReplay1846 : Numerics.SpanFeatureBounds (atomOwner ⟨1846,by decide⟩) (atomSpan ⟨1846,by decide⟩) (atomLeft ⟨1846,by decide⟩) (atomRight ⟨1846,by decide⟩) := by
  have hs : atomSpan ⟨1846,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1846,by decide⟩ = (⟨21251,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1846,by decide⟩ = (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1846_0_0j0
  · exact n1846_0_0j1
  · exact n1846_0_0j2
  · exact n1846_0_0j3
  · exact n1846_0_0j4
  · exact n1846_0_0j5
  · exact n1846_0_0j6
  · exact n1846_0_0j7
  · exact n1846_0_0j8
  · exact n1846_0_0j9
  · exact n1846_0_0j10
private theorem n1847_0_0j0 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t0
private theorem n1847_0_0j1 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t1
private theorem n1847_0_0j2 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t2
private theorem n1847_0_0j3 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t3
private theorem n1847_0_0j5 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t5
private theorem n1847_0_0j6 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1847_0_0v (fun _ => activeSpan122) n1847_0_0t6
private theorem n1847_0_0j7 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t7
private theorem n1847_0_0j8 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t8
private theorem n1847_0_0j9 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1847_0_0v (by simp) n1847_0_0t9
private theorem n1847_0_0j4 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1847_valid endpointValue1848_valid endpointPass1847_4
private theorem n1847_0_0j10 : SpanFeatureComponent (atomOwner ⟨1847,by decide⟩) 122 (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) (⟨16119581,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1847_valid endpointValue1848_valid endpointPass1847_10
theorem atomReplay1847 : Numerics.SpanFeatureBounds (atomOwner ⟨1847,by decide⟩) (atomSpan ⟨1847,by decide⟩) (atomLeft ⟨1847,by decide⟩) (atomRight ⟨1847,by decide⟩) := by
  have hs : atomSpan ⟨1847,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1847,by decide⟩ = (⟨3481797151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1847,by decide⟩ = (⟨16119581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1847_0_0j0
  · exact n1847_0_0j1
  · exact n1847_0_0j2
  · exact n1847_0_0j3
  · exact n1847_0_0j4
  · exact n1847_0_0j5
  · exact n1847_0_0j6
  · exact n1847_0_0j7
  · exact n1847_0_0j8
  · exact n1847_0_0j9
  · exact n1847_0_0j10
private theorem n1848_0_0j0 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t0
private theorem n1848_0_0j1 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t1
private theorem n1848_0_0j2 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t2
private theorem n1848_0_0j3 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t3
private theorem n1848_0_0j5 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t5
private theorem n1848_0_0j6 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1848_0_0v (fun _ => activeSpan122) n1848_0_0t6
private theorem n1848_0_0j7 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t7
private theorem n1848_0_0j8 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t8
private theorem n1848_0_0j9 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1848_0_0v (by simp) n1848_0_0t9
private theorem n1848_0_0j4 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1848_valid endpointValue1849_valid endpointPass1848_4
private theorem n1848_0_0j10 : SpanFeatureComponent (atomOwner ⟨1848,by decide⟩) 122 (⟨16119581,26214400,by decide,by decide⟩ : ℚ) (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1848_valid endpointValue1849_valid endpointPass1848_10
theorem atomReplay1848 : Numerics.SpanFeatureBounds (atomOwner ⟨1848,by decide⟩) (atomSpan ⟨1848,by decide⟩) (atomLeft ⟨1848,by decide⟩) (atomRight ⟨1848,by decide⟩) := by
  have hs : atomSpan ⟨1848,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1848,by decide⟩ = (⟨16119581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1848,by decide⟩ = (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1848_0_0j0
  · exact n1848_0_0j1
  · exact n1848_0_0j2
  · exact n1848_0_0j3
  · exact n1848_0_0j4
  · exact n1848_0_0j5
  · exact n1848_0_0j6
  · exact n1848_0_0j7
  · exact n1848_0_0j8
  · exact n1848_0_0j9
  · exact n1848_0_0j10
private theorem n1849_0_0j0 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t0
private theorem n1849_0_0j1 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t1
private theorem n1849_0_0j2 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t2
private theorem n1849_0_0j3 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t3
private theorem n1849_0_0j5 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t5
private theorem n1849_0_0j6 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1849_0_0v (fun _ => activeSpan122) n1849_0_0t6
private theorem n1849_0_0j7 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t7
private theorem n1849_0_0j8 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t8
private theorem n1849_0_0j9 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1849_0_0v (by simp) n1849_0_0t9
private theorem n1849_0_0j4 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1849_valid endpointValue1850_valid endpointPass1849_4
private theorem n1849_0_0j10 : SpanFeatureComponent (atomOwner ⟨1849,by decide⟩) 122 (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) (⟨54404551,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1849_valid endpointValue1850_valid endpointPass1849_10
theorem atomReplay1849 : Numerics.SpanFeatureBounds (atomOwner ⟨1849,by decide⟩) (atomSpan ⟨1849,by decide⟩) (atomLeft ⟨1849,by decide⟩) (atomRight ⟨1849,by decide⟩) := by
  have hs : atomSpan ⟨1849,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1849,by decide⟩ = (⟨3481860869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1849,by decide⟩ = (⟨54404551,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1849_0_0j0
  · exact n1849_0_0j1
  · exact n1849_0_0j2
  · exact n1849_0_0j3
  · exact n1849_0_0j4
  · exact n1849_0_0j5
  · exact n1849_0_0j6
  · exact n1849_0_0j7
  · exact n1849_0_0j8
  · exact n1849_0_0j9
  · exact n1849_0_0j10
private theorem n1850_0_0j0 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t0
private theorem n1850_0_0j1 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t1
private theorem n1850_0_0j2 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t2
private theorem n1850_0_0j3 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t3
private theorem n1850_0_0j5 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t5
private theorem n1850_0_0j6 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1850_0_0v (fun _ => activeSpan122) n1850_0_0t6
private theorem n1850_0_0j7 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t7
private theorem n1850_0_0j8 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t8
private theorem n1850_0_0j9 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1850_0_0v (by simp) n1850_0_0t9
private theorem n1850_0_0j4 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1850_valid endpointValue1851_valid endpointPass1850_4
private theorem n1850_0_0j10 : SpanFeatureComponent (atomOwner ⟨1850,by decide⟩) 122 (⟨54404551,88473600,by decide,by decide⟩ : ℚ) (⟨5158401,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1850_valid endpointValue1851_valid endpointPass1850_10
theorem atomReplay1850 : Numerics.SpanFeatureBounds (atomOwner ⟨1850,by decide⟩) (atomSpan ⟨1850,by decide⟩) (atomLeft ⟨1850,by decide⟩) (atomRight ⟨1850,by decide⟩) := by
  have hs : atomSpan ⟨1850,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1850,by decide⟩ = (⟨54404551,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1850,by decide⟩ = (⟨5158401,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1850_0_0j0
  · exact n1850_0_0j1
  · exact n1850_0_0j2
  · exact n1850_0_0j3
  · exact n1850_0_0j4
  · exact n1850_0_0j5
  · exact n1850_0_0j6
  · exact n1850_0_0j7
  · exact n1850_0_0j8
  · exact n1850_0_0j9
  · exact n1850_0_0j10
private theorem n1851_0_0j0 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t0
private theorem n1851_0_0j1 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t1
private theorem n1851_0_0j2 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t2
private theorem n1851_0_0j3 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t3
private theorem n1851_0_0j5 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t5
private theorem n1851_0_0j6 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1851_0_0v (fun _ => activeSpan122) n1851_0_0t6
private theorem n1851_0_0j7 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t7
private theorem n1851_0_0j8 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t8
private theorem n1851_0_0j9 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1851_0_0v (by simp) n1851_0_0t9
private theorem n1851_0_0j4 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1851_valid endpointValue1852_valid endpointPass1851_4
private theorem n1851_0_0j10 : SpanFeatureComponent (atomOwner ⟨1851,by decide⟩) 122 (⟨5158401,8388608,by decide,by decide⟩ : ℚ) (⟨435243637,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1851_valid endpointValue1852_valid endpointPass1851_10
theorem atomReplay1851 : Numerics.SpanFeatureBounds (atomOwner ⟨1851,by decide⟩) (atomSpan ⟨1851,by decide⟩) (atomLeft ⟨1851,by decide⟩) (atomRight ⟨1851,by decide⟩) := by
  have hs : atomSpan ⟨1851,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1851,by decide⟩ = (⟨5158401,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1851,by decide⟩ = (⟨435243637,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1851_0_0j0
  · exact n1851_0_0j1
  · exact n1851_0_0j2
  · exact n1851_0_0j3
  · exact n1851_0_0j4
  · exact n1851_0_0j5
  · exact n1851_0_0j6
  · exact n1851_0_0j7
  · exact n1851_0_0j8
  · exact n1851_0_0j9
  · exact n1851_0_0j10
private theorem n1852_0_0j0 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t0
private theorem n1852_0_0j1 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t1
private theorem n1852_0_0j2 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t2
private theorem n1852_0_0j3 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t3
private theorem n1852_0_0j5 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t5
private theorem n1852_0_0j6 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1852_0_0v (fun _ => activeSpan122) n1852_0_0t6
private theorem n1852_0_0j7 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t7
private theorem n1852_0_0j8 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t8
private theorem n1852_0_0j9 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1852_0_0v (by simp) n1852_0_0t9
private theorem n1852_0_0j4 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1852_valid endpointValue1853_valid endpointPass1852_4
private theorem n1852_0_0j10 : SpanFeatureComponent (atomOwner ⟨1852,by decide⟩) 122 (⟨435243637,707788800,by decide,by decide⟩ : ℚ) (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1852_valid endpointValue1853_valid endpointPass1852_10
theorem atomReplay1852 : Numerics.SpanFeatureBounds (atomOwner ⟨1852,by decide⟩) (atomSpan ⟨1852,by decide⟩) (atomLeft ⟨1852,by decide⟩) (atomRight ⟨1852,by decide⟩) := by
  have hs : atomSpan ⟨1852,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1852,by decide⟩ = (⟨435243637,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1852,by decide⟩ = (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1852_0_0j0
  · exact n1852_0_0j1
  · exact n1852_0_0j2
  · exact n1852_0_0j3
  · exact n1852_0_0j4
  · exact n1852_0_0j5
  · exact n1852_0_0j6
  · exact n1852_0_0j7
  · exact n1852_0_0j8
  · exact n1852_0_0j9
  · exact n1852_0_0j10
private theorem n1853_0_0j0 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t0
private theorem n1853_0_0j1 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t1
private theorem n1853_0_0j2 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t2
private theorem n1853_0_0j3 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t3
private theorem n1853_0_0j5 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t5
private theorem n1853_0_0j6 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1853_0_0v (fun _ => activeSpan122) n1853_0_0t6
private theorem n1853_0_0j7 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t7
private theorem n1853_0_0j8 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t8
private theorem n1853_0_0j9 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1853_0_0v (by simp) n1853_0_0t9
private theorem n1853_0_0j4 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1853_valid endpointValue1854_valid endpointPass1853_4
private theorem n1853_0_0j10 : SpanFeatureComponent (atomOwner ⟨1853,by decide⟩) 122 (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) (⟨251881,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1853_valid endpointValue1854_valid endpointPass1853_10
theorem atomReplay1853 : Numerics.SpanFeatureBounds (atomOwner ⟨1853,by decide⟩) (atomSpan ⟨1853,by decide⟩) (atomLeft ⟨1853,by decide⟩) (atomRight ⟨1853,by decide⟩) := by
  have hs : atomSpan ⟨1853,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1853,by decide⟩ = (⟨3481976521,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1853,by decide⟩ = (⟨251881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1853_0_0j0
  · exact n1853_0_0j1
  · exact n1853_0_0j2
  · exact n1853_0_0j3
  · exact n1853_0_0j4
  · exact n1853_0_0j5
  · exact n1853_0_0j6
  · exact n1853_0_0j7
  · exact n1853_0_0j8
  · exact n1853_0_0j9
  · exact n1853_0_0j10
private theorem n1854_0_0j0 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t0
private theorem n1854_0_0j1 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t1
private theorem n1854_0_0j2 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t2
private theorem n1854_0_0j3 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t3
private theorem n1854_0_0j5 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t5
private theorem n1854_0_0j6 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1854_0_0v (fun _ => activeSpan122) n1854_0_0t6
private theorem n1854_0_0j7 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t7
private theorem n1854_0_0j8 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t8
private theorem n1854_0_0j9 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1854_0_0v (by simp) n1854_0_0t9
private theorem n1854_0_0j4 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1854_valid endpointValue1855_valid endpointPass1854_4
private theorem n1854_0_0j10 : SpanFeatureComponent (atomOwner ⟨1854,by decide⟩) 122 (⟨251881,409600,by decide,by decide⟩ : ℚ) (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1854_valid endpointValue1855_valid endpointPass1854_10
theorem atomReplay1854 : Numerics.SpanFeatureBounds (atomOwner ⟨1854,by decide⟩) (atomSpan ⟨1854,by decide⟩) (atomLeft ⟨1854,by decide⟩) (atomRight ⟨1854,by decide⟩) := by
  have hs : atomSpan ⟨1854,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1854,by decide⟩ = (⟨251881,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1854,by decide⟩ = (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1854_0_0j0
  · exact n1854_0_0j1
  · exact n1854_0_0j2
  · exact n1854_0_0j3
  · exact n1854_0_0j4
  · exact n1854_0_0j5
  · exact n1854_0_0j6
  · exact n1854_0_0j7
  · exact n1854_0_0j8
  · exact n1854_0_0j9
  · exact n1854_0_0j10
private theorem n1855_0_0j0 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t0
private theorem n1855_0_0j1 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t1
private theorem n1855_0_0j2 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t2
private theorem n1855_0_0j3 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t3
private theorem n1855_0_0j5 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t5
private theorem n1855_0_0j6 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1855_0_0v (fun _ => activeSpan122) n1855_0_0t6
private theorem n1855_0_0j7 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t7
private theorem n1855_0_0j8 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t8
private theorem n1855_0_0j9 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1855_0_0v (by simp) n1855_0_0t9
private theorem n1855_0_0j4 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1855_valid endpointValue1856_valid endpointPass1855_4
private theorem n1855_0_0j10 : SpanFeatureComponent (atomOwner ⟨1855,by decide⟩) 122 (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) (⟨87051319,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1855_valid endpointValue1856_valid endpointPass1855_10
theorem atomReplay1855 : Numerics.SpanFeatureBounds (atomOwner ⟨1855,by decide⟩) (atomSpan ⟨1855,by decide⟩) (atomLeft ⟨1855,by decide⟩) (atomRight ⟨1855,by decide⟩) := by
  have hs : atomSpan ⟨1855,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1855,by decide⟩ = (⟨3482028359,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1855,by decide⟩ = (⟨87051319,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1855_0_0j0
  · exact n1855_0_0j1
  · exact n1855_0_0j2
  · exact n1855_0_0j3
  · exact n1855_0_0j4
  · exact n1855_0_0j5
  · exact n1855_0_0j6
  · exact n1855_0_0j7
  · exact n1855_0_0j8
  · exact n1855_0_0j9
  · exact n1855_0_0j10

theorem replayPart57 : CoversIndices AtomReplayed 1824 1856 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1824 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1824
  · intro h
    exact atomReplay1825
  · intro h
    exact atomReplay1826
  · intro h
    exact atomReplay1827
  · intro h
    exact atomReplay1828
  · intro h
    exact atomReplay1829
  · intro h
    exact atomReplay1830
  · intro h
    exact atomReplay1831
  · intro h
    exact atomReplay1832
  · intro h
    exact atomReplay1833
  · intro h
    exact atomReplay1834
  · intro h
    exact atomReplay1835
  · intro h
    exact atomReplay1836
  · intro h
    exact atomReplay1837
  · intro h
    exact atomReplay1838
  · intro h
    exact atomReplay1839
  · intro h
    exact atomReplay1840
  · intro h
    exact atomReplay1841
  · intro h
    exact atomReplay1842
  · intro h
    exact atomReplay1843
  · intro h
    exact atomReplay1844
  · intro h
    exact atomReplay1845
  · intro h
    exact atomReplay1846
  · intro h
    exact atomReplay1847
  · intro h
    exact atomReplay1848
  · intro h
    exact atomReplay1849
  · intro h
    exact atomReplay1850
  · intro h
    exact atomReplay1851
  · intro h
    exact atomReplay1852
  · intro h
    exact atomReplay1853
  · intro h
    exact atomReplay1854
  · intro h
    exact atomReplay1855
end Frankl.CertificateFeature
