import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part062
import Frankl.CertificateFeatureReplay.Part060
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1984_0_0j0 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t0
private theorem n1984_0_0j1 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t1
private theorem n1984_0_0j2 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t2
private theorem n1984_0_0j3 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t3
private theorem n1984_0_0j5 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t5
private theorem n1984_0_0j6 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1984_0_0v (fun _ => activeSpan123) n1984_0_0t6
private theorem n1984_0_0j7 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t7
private theorem n1984_0_0j8 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t8
private theorem n1984_0_0j9 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1984_0_0v (by simp) n1984_0_0t9
private theorem n1984_0_0j4 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1984_valid endpointValue1985_valid endpointPass1984_4
private theorem n1984_0_0j10 : SpanFeatureComponent (atomOwner ⟨1984,by decide⟩) 123 (⟨16135883,26214400,by decide,by decide⟩ : ℚ) (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1984_valid endpointValue1985_valid endpointPass1984_10
theorem atomReplay1984 : Numerics.SpanFeatureBounds (atomOwner ⟨1984,by decide⟩) (atomSpan ⟨1984,by decide⟩) (atomLeft ⟨1984,by decide⟩) (atomRight ⟨1984,by decide⟩) := by
  have hs : atomSpan ⟨1984,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1984,by decide⟩ = (⟨16135883,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1984,by decide⟩ = (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1984_0_0j0
  · exact n1984_0_0j1
  · exact n1984_0_0j2
  · exact n1984_0_0j3
  · exact n1984_0_0j4
  · exact n1984_0_0j5
  · exact n1984_0_0j6
  · exact n1984_0_0j7
  · exact n1984_0_0j8
  · exact n1984_0_0j9
  · exact n1984_0_0j10
private theorem n1985_0_0j0 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t0
private theorem n1985_0_0j1 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t1
private theorem n1985_0_0j2 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t2
private theorem n1985_0_0j3 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t3
private theorem n1985_0_0j5 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t5
private theorem n1985_0_0j6 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1985_0_0v (fun _ => activeSpan123) n1985_0_0t6
private theorem n1985_0_0j7 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t7
private theorem n1985_0_0j8 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t8
private theorem n1985_0_0j9 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1985_0_0v (by simp) n1985_0_0t9
private theorem n1985_0_0j4 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1985_valid endpointValue1986_valid endpointPass1985_4
private theorem n1985_0_0j10 : SpanFeatureComponent (atomOwner ⟨1985,by decide⟩) 123 (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1985_valid endpointValue1986_valid endpointPass1985_10
theorem atomReplay1985 : Numerics.SpanFeatureBounds (atomOwner ⟨1985,by decide⟩) (atomSpan ⟨1985,by decide⟩) (atomLeft ⟨1985,by decide⟩) (atomRight ⟨1985,by decide⟩) := by
  have hs : atomSpan ⟨1985,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1985,by decide⟩ = (⟨27883092923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1985,by decide⟩ = (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1985_0_0j0
  · exact n1985_0_0j1
  · exact n1985_0_0j2
  · exact n1985_0_0j3
  · exact n1985_0_0j4
  · exact n1985_0_0j5
  · exact n1985_0_0j6
  · exact n1985_0_0j7
  · exact n1985_0_0j8
  · exact n1985_0_0j9
  · exact n1985_0_0j10
private theorem n1986_0_0j0 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t0
private theorem n1986_0_0j1 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t1
private theorem n1986_0_0j2 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t2
private theorem n1986_0_0j3 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t3
private theorem n1986_0_0j5 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t5
private theorem n1986_0_0j6 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1986_0_0v (fun _ => activeSpan123) n1986_0_0t6
private theorem n1986_0_0j7 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t7
private theorem n1986_0_0j8 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t8
private theorem n1986_0_0j9 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1986_0_0v (by simp) n1986_0_0t9
private theorem n1986_0_0j4 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1986_valid endpointValue1987_valid endpointPass1986_4
private theorem n1986_0_0j10 : SpanFeatureComponent (atomOwner ⟨1986,by decide⟩) 123 (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1986_valid endpointValue1987_valid endpointPass1986_10
theorem atomReplay1986 : Numerics.SpanFeatureBounds (atomOwner ⟨1986,by decide⟩) (atomSpan ⟨1986,by decide⟩) (atomLeft ⟨1986,by decide⟩) (atomRight ⟨1986,by decide⟩) := by
  have hs : atomSpan ⟨1986,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1986,by decide⟩ = (⟨3485422673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1986,by decide⟩ = (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1986_0_0j0
  · exact n1986_0_0j1
  · exact n1986_0_0j2
  · exact n1986_0_0j3
  · exact n1986_0_0j4
  · exact n1986_0_0j5
  · exact n1986_0_0j6
  · exact n1986_0_0j7
  · exact n1986_0_0j8
  · exact n1986_0_0j9
  · exact n1986_0_0j10
private theorem n1987_0_0j0 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t0
private theorem n1987_0_0j1 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t1
private theorem n1987_0_0j2 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t2
private theorem n1987_0_0j3 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t3
private theorem n1987_0_0j5 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t5
private theorem n1987_0_0j6 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1987_0_0v (fun _ => activeSpan123) n1987_0_0t6
private theorem n1987_0_0j7 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t7
private theorem n1987_0_0j8 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t8
private theorem n1987_0_0j9 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1987_0_0v (by simp) n1987_0_0t9
private theorem n1987_0_0j4 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1987_valid endpointValue1988_valid endpointPass1987_4
private theorem n1987_0_0j10 : SpanFeatureComponent (atomOwner ⟨1987,by decide⟩) 123 (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) (⟨850951,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1987_valid endpointValue1988_valid endpointPass1987_10
theorem atomReplay1987 : Numerics.SpanFeatureBounds (atomOwner ⟨1987,by decide⟩) (atomSpan ⟨1987,by decide⟩) (atomLeft ⟨1987,by decide⟩) (atomRight ⟨1987,by decide⟩) := by
  have hs : atomSpan ⟨1987,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1987,by decide⟩ = (⟨1032728563,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1987,by decide⟩ = (⟨850951,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1987_0_0j0
  · exact n1987_0_0j1
  · exact n1987_0_0j2
  · exact n1987_0_0j3
  · exact n1987_0_0j4
  · exact n1987_0_0j5
  · exact n1987_0_0j6
  · exact n1987_0_0j7
  · exact n1987_0_0j8
  · exact n1987_0_0j9
  · exact n1987_0_0j10
private theorem n1988_0_0j0 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t0
private theorem n1988_0_0j1 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t1
private theorem n1988_0_0j2 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t2
private theorem n1988_0_0j3 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t3
private theorem n1988_0_0j5 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t5
private theorem n1988_0_0j6 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1988_0_0v (fun _ => activeSpan123) n1988_0_0t6
private theorem n1988_0_0j7 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t7
private theorem n1988_0_0j8 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t8
private theorem n1988_0_0j9 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1988_0_0v (by simp) n1988_0_0t9
private theorem n1988_0_0j4 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1988_valid endpointValue1989_valid endpointPass1988_4
private theorem n1988_0_0j10 : SpanFeatureComponent (atomOwner ⟨1988,by decide⟩) 123 (⟨850951,1382400,by decide,by decide⟩ : ℚ) (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1988_valid endpointValue1989_valid endpointPass1988_10
theorem atomReplay1988 : Numerics.SpanFeatureBounds (atomOwner ⟨1988,by decide⟩) (atomSpan ⟨1988,by decide⟩) (atomLeft ⟨1988,by decide⟩) (atomRight ⟨1988,by decide⟩) := by
  have hs : atomSpan ⟨1988,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1988,by decide⟩ = (⟨850951,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1988,by decide⟩ = (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1988_0_0j0
  · exact n1988_0_0j1
  · exact n1988_0_0j2
  · exact n1988_0_0j3
  · exact n1988_0_0j4
  · exact n1988_0_0j5
  · exact n1988_0_0j6
  · exact n1988_0_0j7
  · exact n1988_0_0j8
  · exact n1988_0_0j9
  · exact n1988_0_0j10
private theorem n1989_0_0j0 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t0
private theorem n1989_0_0j1 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t1
private theorem n1989_0_0j2 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t2
private theorem n1989_0_0j3 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t3
private theorem n1989_0_0j5 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t5
private theorem n1989_0_0j6 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1989_0_0v (fun _ => activeSpan123) n1989_0_0t6
private theorem n1989_0_0j7 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t7
private theorem n1989_0_0j8 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t8
private theorem n1989_0_0j9 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1989_0_0v (by simp) n1989_0_0t9
private theorem n1989_0_0j4 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1989_valid endpointValue1990_valid endpointPass1989_4
private theorem n1989_0_0j10 : SpanFeatureComponent (atomOwner ⟨1989,by decide⟩) 123 (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) (⟨129095133,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1989_valid endpointValue1990_valid endpointPass1989_10
theorem atomReplay1989 : Numerics.SpanFeatureBounds (atomOwner ⟨1989,by decide⟩) (atomSpan ⟨1989,by decide⟩) (atomLeft ⟨1989,by decide⟩) (atomRight ⟨1989,by decide⟩) := by
  have hs : atomSpan ⟨1989,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1989,by decide⟩ = (⟨27884254879,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1989,by decide⟩ = (⟨129095133,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1989_0_0j0
  · exact n1989_0_0j1
  · exact n1989_0_0j2
  · exact n1989_0_0j3
  · exact n1989_0_0j4
  · exact n1989_0_0j5
  · exact n1989_0_0j6
  · exact n1989_0_0j7
  · exact n1989_0_0j8
  · exact n1989_0_0j9
  · exact n1989_0_0j10
private theorem n1990_0_0j0 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t0
private theorem n1990_0_0j1 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t1
private theorem n1990_0_0j2 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t2
private theorem n1990_0_0j3 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t3
private theorem n1990_0_0j5 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t5
private theorem n1990_0_0j6 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1990_0_0v (fun _ => activeSpan123) n1990_0_0t6
private theorem n1990_0_0j7 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t7
private theorem n1990_0_0j8 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t8
private theorem n1990_0_0j9 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1990_0_0v (by simp) n1990_0_0t9
private theorem n1990_0_0j4 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1990_valid endpointValue1991_valid endpointPass1990_4
private theorem n1990_0_0j10 : SpanFeatureComponent (atomOwner ⟨1990,by decide⟩) 123 (⟨129095133,209715200,by decide,by decide⟩ : ℚ) (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1990_valid endpointValue1991_valid endpointPass1990_10
theorem atomReplay1990 : Numerics.SpanFeatureBounds (atomOwner ⟨1990,by decide⟩) (atomSpan ⟨1990,by decide⟩) (atomLeft ⟨1990,by decide⟩) (atomRight ⟨1990,by decide⟩) := by
  have hs : atomSpan ⟨1990,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1990,by decide⟩ = (⟨129095133,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1990,by decide⟩ = (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1990_0_0j0
  · exact n1990_0_0j1
  · exact n1990_0_0j2
  · exact n1990_0_0j3
  · exact n1990_0_0j4
  · exact n1990_0_0j5
  · exact n1990_0_0j6
  · exact n1990_0_0j7
  · exact n1990_0_0j8
  · exact n1990_0_0j9
  · exact n1990_0_0j10
private theorem n1991_0_0j0 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t0
private theorem n1991_0_0j1 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t1
private theorem n1991_0_0j2 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t2
private theorem n1991_0_0j3 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t3
private theorem n1991_0_0j5 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t5
private theorem n1991_0_0j6 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1991_0_0v (fun _ => activeSpan123) n1991_0_0t6
private theorem n1991_0_0j7 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t7
private theorem n1991_0_0j8 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t8
private theorem n1991_0_0j9 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1991_0_0v (by simp) n1991_0_0t9
private theorem n1991_0_0j4 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1991_valid endpointValue1992_valid endpointPass1991_4
private theorem n1991_0_0j10 : SpanFeatureComponent (atomOwner ⟨1991,by decide⟩) 123 (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) (⟨435705319,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1991_valid endpointValue1992_valid endpointPass1991_10
theorem atomReplay1991 : Numerics.SpanFeatureBounds (atomOwner ⟨1991,by decide⟩) (atomSpan ⟨1991,by decide⟩) (atomLeft ⟨1991,by decide⟩) (atomRight ⟨1991,by decide⟩) := by
  have hs : atomSpan ⟨1991,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1991,by decide⟩ = (⟨27884843909,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1991,by decide⟩ = (⟨435705319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1991_0_0j0
  · exact n1991_0_0j1
  · exact n1991_0_0j2
  · exact n1991_0_0j3
  · exact n1991_0_0j4
  · exact n1991_0_0j5
  · exact n1991_0_0j6
  · exact n1991_0_0j7
  · exact n1991_0_0j8
  · exact n1991_0_0j9
  · exact n1991_0_0j10
private theorem n1992_0_0j0 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t0
private theorem n1992_0_0j1 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t1
private theorem n1992_0_0j2 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t2
private theorem n1992_0_0j3 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t3
private theorem n1992_0_0j5 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t5
private theorem n1992_0_0j6 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1992_0_0v (fun _ => activeSpan123) n1992_0_0t6
private theorem n1992_0_0j7 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t7
private theorem n1992_0_0j8 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t8
private theorem n1992_0_0j9 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1992_0_0v (by simp) n1992_0_0t9
private theorem n1992_0_0j4 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1992_valid endpointValue1993_valid endpointPass1992_4
private theorem n1992_0_0j10 : SpanFeatureComponent (atomOwner ⟨1992,by decide⟩) 123 (⟨435705319,707788800,by decide,by decide⟩ : ℚ) (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1992_valid endpointValue1993_valid endpointPass1992_10
theorem atomReplay1992 : Numerics.SpanFeatureBounds (atomOwner ⟨1992,by decide⟩) (atomSpan ⟨1992,by decide⟩) (atomLeft ⟨1992,by decide⟩) (atomRight ⟨1992,by decide⟩) := by
  have hs : atomSpan ⟨1992,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1992,by decide⟩ = (⟨435705319,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1992,by decide⟩ = (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1992_0_0j0
  · exact n1992_0_0j1
  · exact n1992_0_0j2
  · exact n1992_0_0j3
  · exact n1992_0_0j4
  · exact n1992_0_0j5
  · exact n1992_0_0j6
  · exact n1992_0_0j7
  · exact n1992_0_0j8
  · exact n1992_0_0j9
  · exact n1992_0_0j10
private theorem n1993_0_0j0 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t0
private theorem n1993_0_0j1 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t1
private theorem n1993_0_0j2 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t2
private theorem n1993_0_0j3 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t3
private theorem n1993_0_0j5 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t5
private theorem n1993_0_0j6 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1993_0_0v (fun _ => activeSpan123) n1993_0_0t6
private theorem n1993_0_0j7 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t7
private theorem n1993_0_0j8 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t8
private theorem n1993_0_0j9 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1993_0_0v (by simp) n1993_0_0t9
private theorem n1993_0_0j4 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1993_valid endpointValue1994_valid endpointPass1993_4
private theorem n1993_0_0j10 : SpanFeatureComponent (atomOwner ⟨1993,by decide⟩) 123 (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1993_valid endpointValue1994_valid endpointPass1993_10
theorem atomReplay1993 : Numerics.SpanFeatureBounds (atomOwner ⟨1993,by decide⟩) (atomSpan ⟨1993,by decide⟩) (atomLeft ⟨1993,by decide⟩) (atomRight ⟨1993,by decide⟩) := by
  have hs : atomSpan ⟨1993,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1993,by decide⟩ = (⟨1032794009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1993,by decide⟩ = (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1993_0_0j0
  · exact n1993_0_0j1
  · exact n1993_0_0j2
  · exact n1993_0_0j3
  · exact n1993_0_0j4
  · exact n1993_0_0j5
  · exact n1993_0_0j6
  · exact n1993_0_0j7
  · exact n1993_0_0j8
  · exact n1993_0_0j9
  · exact n1993_0_0j10
private theorem n1994_0_0j0 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t0
private theorem n1994_0_0j1 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t1
private theorem n1994_0_0j2 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t2
private theorem n1994_0_0j3 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t3
private theorem n1994_0_0j5 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t5
private theorem n1994_0_0j6 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1994_0_0v (fun _ => activeSpan123) n1994_0_0t6
private theorem n1994_0_0j7 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t7
private theorem n1994_0_0j8 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t8
private theorem n1994_0_0j9 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1994_0_0v (by simp) n1994_0_0t9
private theorem n1994_0_0j4 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1994_valid endpointValue1995_valid endpointPass1994_4
private theorem n1994_0_0j10 : SpanFeatureComponent (atomOwner ⟨1994,by decide⟩) 123 (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1994_valid endpointValue1995_valid endpointPass1994_10
theorem atomReplay1994 : Numerics.SpanFeatureBounds (atomOwner ⟨1994,by decide⟩) (atomSpan ⟨1994,by decide⟩) (atomLeft ⟨1994,by decide⟩) (atomRight ⟨1994,by decide⟩) := by
  have hs : atomSpan ⟨1994,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1994,by decide⟩ = (⟨3485717173,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1994,by decide⟩ = (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1994_0_0j0
  · exact n1994_0_0j1
  · exact n1994_0_0j2
  · exact n1994_0_0j3
  · exact n1994_0_0j4
  · exact n1994_0_0j5
  · exact n1994_0_0j6
  · exact n1994_0_0j7
  · exact n1994_0_0j8
  · exact n1994_0_0j9
  · exact n1994_0_0j10
private theorem n1995_0_0j0 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t0
private theorem n1995_0_0j1 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t1
private theorem n1995_0_0j2 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t2
private theorem n1995_0_0j3 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t3
private theorem n1995_0_0j5 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t5
private theorem n1995_0_0j6 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1995_0_0v (fun _ => activeSpan123) n1995_0_0t6
private theorem n1995_0_0j7 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t7
private theorem n1995_0_0j8 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t8
private theorem n1995_0_0j9 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1995_0_0v (by simp) n1995_0_0t9
private theorem n1995_0_0j4 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1995_valid endpointValue1996_valid endpointPass1995_4
private theorem n1995_0_0j10 : SpanFeatureComponent (atomOwner ⟨1995,by decide⟩) 123 (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) (⟨2017241,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1995_valid endpointValue1996_valid endpointPass1995_10
theorem atomReplay1995 : Numerics.SpanFeatureBounds (atomOwner ⟨1995,by decide⟩) (atomSpan ⟨1995,by decide⟩) (atomLeft ⟨1995,by decide⟩) (atomRight ⟨1995,by decide⟩) := by
  have hs : atomSpan ⟨1995,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1995,by decide⟩ = (⟨27886037833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1995,by decide⟩ = (⟨2017241,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1995_0_0j0
  · exact n1995_0_0j1
  · exact n1995_0_0j2
  · exact n1995_0_0j3
  · exact n1995_0_0j4
  · exact n1995_0_0j5
  · exact n1995_0_0j6
  · exact n1995_0_0j7
  · exact n1995_0_0j8
  · exact n1995_0_0j9
  · exact n1995_0_0j10
private theorem n1996_0_0j0 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t0
private theorem n1996_0_0j1 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t1
private theorem n1996_0_0j2 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t2
private theorem n1996_0_0j3 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t3
private theorem n1996_0_0j5 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t5
private theorem n1996_0_0j6 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1996_0_0v (fun _ => activeSpan123) n1996_0_0t6
private theorem n1996_0_0j7 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t7
private theorem n1996_0_0j8 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t8
private theorem n1996_0_0j9 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1996_0_0v (by simp) n1996_0_0t9
private theorem n1996_0_0j4 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1996_valid endpointValue1997_valid endpointPass1996_4
private theorem n1996_0_0j10 : SpanFeatureComponent (atomOwner ⟨1996,by decide⟩) 123 (⟨2017241,3276800,by decide,by decide⟩ : ℚ) (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1996_valid endpointValue1997_valid endpointPass1996_10
theorem atomReplay1996 : Numerics.SpanFeatureBounds (atomOwner ⟨1996,by decide⟩) (atomSpan ⟨1996,by decide⟩) (atomLeft ⟨1996,by decide⟩) (atomRight ⟨1996,by decide⟩) := by
  have hs : atomSpan ⟨1996,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1996,by decide⟩ = (⟨2017241,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1996,by decide⟩ = (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1996_0_0j0
  · exact n1996_0_0j1
  · exact n1996_0_0j2
  · exact n1996_0_0j3
  · exact n1996_0_0j4
  · exact n1996_0_0j5
  · exact n1996_0_0j6
  · exact n1996_0_0j7
  · exact n1996_0_0j8
  · exact n1996_0_0j9
  · exact n1996_0_0j10
private theorem n1997_0_0j0 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t0
private theorem n1997_0_0j1 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t1
private theorem n1997_0_0j2 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t2
private theorem n1997_0_0j3 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t3
private theorem n1997_0_0j5 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t5
private theorem n1997_0_0j6 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1997_0_0v (fun _ => activeSpan123) n1997_0_0t6
private theorem n1997_0_0j7 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t7
private theorem n1997_0_0j8 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t8
private theorem n1997_0_0j9 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1997_0_0v (by simp) n1997_0_0t9
private theorem n1997_0_0j4 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1997_valid endpointValue1998_valid endpointPass1997_4
private theorem n1997_0_0j10 : SpanFeatureComponent (atomOwner ⟨1997,by decide⟩) 123 (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1997_valid endpointValue1998_valid endpointPass1997_10
theorem atomReplay1997 : Numerics.SpanFeatureBounds (atomOwner ⟨1997,by decide⟩) (atomSpan ⟨1997,by decide⟩) (atomLeft ⟨1997,by decide⟩) (atomRight ⟨1997,by decide⟩) := by
  have hs : atomSpan ⟨1997,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1997,by decide⟩ = (⟨27886642631,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1997,by decide⟩ = (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1997_0_0j0
  · exact n1997_0_0j1
  · exact n1997_0_0j2
  · exact n1997_0_0j3
  · exact n1997_0_0j4
  · exact n1997_0_0j5
  · exact n1997_0_0j6
  · exact n1997_0_0j7
  · exact n1997_0_0j8
  · exact n1997_0_0j9
  · exact n1997_0_0j10
private theorem n1998_0_0j0 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t0
private theorem n1998_0_0j1 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t1
private theorem n1998_0_0j2 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t2
private theorem n1998_0_0j3 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t3
private theorem n1998_0_0j5 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t5
private theorem n1998_0_0j6 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1998_0_0v (fun _ => activeSpan123) n1998_0_0t6
private theorem n1998_0_0j7 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t7
private theorem n1998_0_0j8 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t8
private theorem n1998_0_0j9 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1998_0_0v (by simp) n1998_0_0t9
private theorem n1998_0_0j4 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1998_valid endpointValue1999_valid endpointPass1998_4
private theorem n1998_0_0j10 : SpanFeatureComponent (atomOwner ⟨1998,by decide⟩) 123 (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1998_valid endpointValue1999_valid endpointPass1998_10
theorem atomReplay1998 : Numerics.SpanFeatureBounds (atomOwner ⟨1998,by decide⟩) (atomSpan ⟨1998,by decide⟩) (atomLeft ⟨1998,by decide⟩) (atomRight ⟨1998,by decide⟩) := by
  have hs : atomSpan ⟨1998,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1998,by decide⟩ = (⟨3485868371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1998,by decide⟩ = (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1998_0_0j0
  · exact n1998_0_0j1
  · exact n1998_0_0j2
  · exact n1998_0_0j3
  · exact n1998_0_0j4
  · exact n1998_0_0j5
  · exact n1998_0_0j6
  · exact n1998_0_0j7
  · exact n1998_0_0j8
  · exact n1998_0_0j9
  · exact n1998_0_0j10
private theorem n1999_0_0j0 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t0
private theorem n1999_0_0j1 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t1
private theorem n1999_0_0j2 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t2
private theorem n1999_0_0j3 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t3
private theorem n1999_0_0j5 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t5
private theorem n1999_0_0j6 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1999_0_0v (fun _ => activeSpan123) n1999_0_0t6
private theorem n1999_0_0j7 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t7
private theorem n1999_0_0j8 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t8
private theorem n1999_0_0j9 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1999_0_0v (by simp) n1999_0_0t9
private theorem n1999_0_0j4 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1999_valid endpointValue2000_valid endpointPass1999_4
private theorem n1999_0_0j10 : SpanFeatureComponent (atomOwner ⟨1999,by decide⟩) 123 (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) (⟨435743117,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1999_valid endpointValue2000_valid endpointPass1999_10
theorem atomReplay1999 : Numerics.SpanFeatureBounds (atomOwner ⟨1999,by decide⟩) (atomSpan ⟨1999,by decide⟩) (atomLeft ⟨1999,by decide⟩) (atomRight ⟨1999,by decide⟩) := by
  have hs : atomSpan ⟨1999,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1999,by decide⟩ = (⟨1032861207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1999,by decide⟩ = (⟨435743117,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1999_0_0j0
  · exact n1999_0_0j1
  · exact n1999_0_0j2
  · exact n1999_0_0j3
  · exact n1999_0_0j4
  · exact n1999_0_0j5
  · exact n1999_0_0j6
  · exact n1999_0_0j7
  · exact n1999_0_0j8
  · exact n1999_0_0j9
  · exact n1999_0_0j10
private theorem n2000_0_0j0 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t0
private theorem n2000_0_0j1 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t1
private theorem n2000_0_0j2 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t2
private theorem n2000_0_0j3 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t3
private theorem n2000_0_0j5 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t5
private theorem n2000_0_0j6 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2000_0_0v (fun _ => activeSpan123) n2000_0_0t6
private theorem n2000_0_0j7 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t7
private theorem n2000_0_0j8 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t8
private theorem n2000_0_0j9 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2000_0_0v (by simp) n2000_0_0t9
private theorem n2000_0_0j4 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2000_valid endpointValue2001_valid endpointPass2000_4
private theorem n2000_0_0j10 : SpanFeatureComponent (atomOwner ⟨2000,by decide⟩) 123 (⟨435743117,707788800,by decide,by decide⟩ : ℚ) (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2000_valid endpointValue2001_valid endpointPass2000_10
theorem atomReplay2000 : Numerics.SpanFeatureBounds (atomOwner ⟨2000,by decide⟩) (atomSpan ⟨2000,by decide⟩) (atomLeft ⟨2000,by decide⟩) (atomRight ⟨2000,by decide⟩) := by
  have hs : atomSpan ⟨2000,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2000,by decide⟩ = (⟨435743117,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2000,by decide⟩ = (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2000_0_0j0
  · exact n2000_0_0j1
  · exact n2000_0_0j2
  · exact n2000_0_0j3
  · exact n2000_0_0j4
  · exact n2000_0_0j5
  · exact n2000_0_0j6
  · exact n2000_0_0j7
  · exact n2000_0_0j8
  · exact n2000_0_0j9
  · exact n2000_0_0j10
private theorem n2001_0_0j0 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t0
private theorem n2001_0_0j1 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t1
private theorem n2001_0_0j2 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t2
private theorem n2001_0_0j3 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t3
private theorem n2001_0_0j5 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t5
private theorem n2001_0_0j6 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2001_0_0v (fun _ => activeSpan123) n2001_0_0t6
private theorem n2001_0_0j7 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t7
private theorem n2001_0_0j8 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t8
private theorem n2001_0_0j9 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2001_0_0v (by simp) n2001_0_0t9
private theorem n2001_0_0j4 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2001_valid endpointValue2002_valid endpointPass2001_4
private theorem n2001_0_0j10 : SpanFeatureComponent (atomOwner ⟨2001,by decide⟩) 123 (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) (⟨129111931,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2001_valid endpointValue2002_valid endpointPass2001_10
theorem atomReplay2001 : Numerics.SpanFeatureBounds (atomOwner ⟨2001,by decide⟩) (atomSpan ⟨2001,by decide⟩) (atomLeft ⟨2001,by decide⟩) (atomRight ⟨2001,by decide⟩) := by
  have hs : atomSpan ⟨2001,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2001,by decide⟩ = (⟨27887867659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2001,by decide⟩ = (⟨129111931,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2001_0_0j0
  · exact n2001_0_0j1
  · exact n2001_0_0j2
  · exact n2001_0_0j3
  · exact n2001_0_0j4
  · exact n2001_0_0j5
  · exact n2001_0_0j6
  · exact n2001_0_0j7
  · exact n2001_0_0j8
  · exact n2001_0_0j9
  · exact n2001_0_0j10
private theorem n2002_0_0j0 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t0
private theorem n2002_0_0j1 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t1
private theorem n2002_0_0j2 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t2
private theorem n2002_0_0j3 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t3
private theorem n2002_0_0j5 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t5
private theorem n2002_0_0j6 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2002_0_0v (fun _ => activeSpan123) n2002_0_0t6
private theorem n2002_0_0j7 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t7
private theorem n2002_0_0j8 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t8
private theorem n2002_0_0j9 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2002_0_0v (by simp) n2002_0_0t9
private theorem n2002_0_0j4 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2002_valid endpointValue2003_valid endpointPass2002_4
private theorem n2002_0_0j10 : SpanFeatureComponent (atomOwner ⟨2002,by decide⟩) 123 (⟨129111931,209715200,by decide,by decide⟩ : ℚ) (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2002_valid endpointValue2003_valid endpointPass2002_10
theorem atomReplay2002 : Numerics.SpanFeatureBounds (atomOwner ⟨2002,by decide⟩) (atomSpan ⟨2002,by decide⟩) (atomLeft ⟨2002,by decide⟩) (atomRight ⟨2002,by decide⟩) := by
  have hs : atomSpan ⟨2002,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2002,by decide⟩ = (⟨129111931,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2002,by decide⟩ = (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2002_0_0j0
  · exact n2002_0_0j1
  · exact n2002_0_0j2
  · exact n2002_0_0j3
  · exact n2002_0_0j4
  · exact n2002_0_0j5
  · exact n2002_0_0j6
  · exact n2002_0_0j7
  · exact n2002_0_0j8
  · exact n2002_0_0j9
  · exact n2002_0_0j10
private theorem n2003_0_0j0 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t0
private theorem n2003_0_0j1 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t1
private theorem n2003_0_0j2 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t2
private theorem n2003_0_0j3 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t3
private theorem n2003_0_0j5 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t5
private theorem n2003_0_0j6 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2003_0_0v (fun _ => activeSpan123) n2003_0_0t6
private theorem n2003_0_0j7 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t7
private theorem n2003_0_0j8 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t8
private theorem n2003_0_0j9 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2003_0_0v (by simp) n2003_0_0t9
private theorem n2003_0_0j4 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2003_valid endpointValue2004_valid endpointPass2003_4
private theorem n2003_0_0j10 : SpanFeatureComponent (atomOwner ⟨2003,by decide⟩) 123 (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) (⟨6808789,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2003_valid endpointValue2004_valid endpointPass2003_10
theorem atomReplay2003 : Numerics.SpanFeatureBounds (atomOwner ⟨2003,by decide⟩) (atomSpan ⟨2003,by decide⟩) (atomLeft ⟨2003,by decide⟩) (atomRight ⟨2003,by decide⟩) := by
  have hs : atomSpan ⟨2003,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2003,by decide⟩ = (⟨27888487793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2003,by decide⟩ = (⟨6808789,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2003_0_0j0
  · exact n2003_0_0j1
  · exact n2003_0_0j2
  · exact n2003_0_0j3
  · exact n2003_0_0j4
  · exact n2003_0_0j5
  · exact n2003_0_0j6
  · exact n2003_0_0j7
  · exact n2003_0_0j8
  · exact n2003_0_0j9
  · exact n2003_0_0j10
private theorem n2004_0_0j0 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t0
private theorem n2004_0_0j1 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t1
private theorem n2004_0_0j2 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t2
private theorem n2004_0_0j3 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t3
private theorem n2004_0_0j5 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t5
private theorem n2004_0_0j6 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2004_0_0v (fun _ => activeSpan123) n2004_0_0t6
private theorem n2004_0_0j7 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t7
private theorem n2004_0_0j8 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t8
private theorem n2004_0_0j9 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2004_0_0v (by simp) n2004_0_0t9
private theorem n2004_0_0j4 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2004_valid endpointValue2005_valid endpointPass2004_4
private theorem n2004_0_0j10 : SpanFeatureComponent (atomOwner ⟨2004,by decide⟩) 123 (⟨6808789,11059200,by decide,by decide⟩ : ℚ) (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2004_valid endpointValue2005_valid endpointPass2004_10
theorem atomReplay2004 : Numerics.SpanFeatureBounds (atomOwner ⟨2004,by decide⟩) (atomSpan ⟨2004,by decide⟩) (atomLeft ⟨2004,by decide⟩) (atomRight ⟨2004,by decide⟩) := by
  have hs : atomSpan ⟨2004,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2004,by decide⟩ = (⟨6808789,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2004,by decide⟩ = (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2004_0_0j0
  · exact n2004_0_0j1
  · exact n2004_0_0j2
  · exact n2004_0_0j3
  · exact n2004_0_0j4
  · exact n2004_0_0j5
  · exact n2004_0_0j6
  · exact n2004_0_0j7
  · exact n2004_0_0j8
  · exact n2004_0_0j9
  · exact n2004_0_0j10
private theorem n2005_0_0j0 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t0
private theorem n2005_0_0j1 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t1
private theorem n2005_0_0j2 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t2
private theorem n2005_0_0j3 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t3
private theorem n2005_0_0j5 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t5
private theorem n2005_0_0j6 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2005_0_0v (fun _ => activeSpan123) n2005_0_0t6
private theorem n2005_0_0j7 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t7
private theorem n2005_0_0j8 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t8
private theorem n2005_0_0j9 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2005_0_0v (by simp) n2005_0_0t9
private theorem n2005_0_0j4 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2005_valid endpointValue2006_valid endpointPass2005_4
private theorem n2005_0_0j10 : SpanFeatureComponent (atomOwner ⟨2005,by decide⟩) 123 (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2005_valid endpointValue2006_valid endpointPass2005_10
theorem atomReplay2005 : Numerics.SpanFeatureBounds (atomOwner ⟨2005,by decide⟩) (atomSpan ⟨2005,by decide⟩) (atomLeft ⟨2005,by decide⟩) (atomRight ⟨2005,by decide⟩) := by
  have hs : atomSpan ⟨2005,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2005,by decide⟩ = (⟨1032930109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2005,by decide⟩ = (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2005_0_0j0
  · exact n2005_0_0j1
  · exact n2005_0_0j2
  · exact n2005_0_0j3
  · exact n2005_0_0j4
  · exact n2005_0_0j5
  · exact n2005_0_0j6
  · exact n2005_0_0j7
  · exact n2005_0_0j8
  · exact n2005_0_0j9
  · exact n2005_0_0j10
private theorem n2006_0_0j0 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t0
private theorem n2006_0_0j1 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t1
private theorem n2006_0_0j2 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t2
private theorem n2006_0_0j3 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t3
private theorem n2006_0_0j5 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t5
private theorem n2006_0_0j6 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2006_0_0v (fun _ => activeSpan123) n2006_0_0t6
private theorem n2006_0_0j7 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t7
private theorem n2006_0_0j8 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t8
private theorem n2006_0_0j9 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2006_0_0v (by simp) n2006_0_0t9
private theorem n2006_0_0j4 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2006_valid endpointValue2007_valid endpointPass2006_4
private theorem n2006_0_0j10 : SpanFeatureComponent (atomOwner ⟨2006,by decide⟩) 123 (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2006_valid endpointValue2007_valid endpointPass2006_10
theorem atomReplay2006 : Numerics.SpanFeatureBounds (atomOwner ⟨2006,by decide⟩) (atomSpan ⟨2006,by decide⟩) (atomLeft ⟨2006,by decide⟩) (atomRight ⟨2006,by decide⟩) := by
  have hs : atomSpan ⟨2006,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2006,by decide⟩ = (⟨3486178423,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2006,by decide⟩ = (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2006_0_0j0
  · exact n2006_0_0j1
  · exact n2006_0_0j2
  · exact n2006_0_0j3
  · exact n2006_0_0j4
  · exact n2006_0_0j5
  · exact n2006_0_0j6
  · exact n2006_0_0j7
  · exact n2006_0_0j8
  · exact n2006_0_0j9
  · exact n2006_0_0j10
private theorem n2007_0_0j0 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t0
private theorem n2007_0_0j1 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t1
private theorem n2007_0_0j2 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t2
private theorem n2007_0_0j3 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t3
private theorem n2007_0_0j5 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t5
private theorem n2007_0_0j6 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2007_0_0v (fun _ => activeSpan123) n2007_0_0t6
private theorem n2007_0_0j7 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t7
private theorem n2007_0_0j8 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t8
private theorem n2007_0_0j9 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2007_0_0v (by simp) n2007_0_0t9
private theorem n2007_0_0j4 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2007_valid endpointValue2008_valid endpointPass2007_4
private theorem n2007_0_0j10 : SpanFeatureComponent (atomOwner ⟨2007,by decide⟩) 123 (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) (⟨16140081,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2007_valid endpointValue2008_valid endpointPass2007_10
theorem atomReplay2007 : Numerics.SpanFeatureBounds (atomOwner ⟨2007,by decide⟩) (atomSpan ⟨2007,by decide⟩) (atomLeft ⟨2007,by decide⟩) (atomRight ⟨2007,by decide⟩) := by
  have hs : atomSpan ⟨2007,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2007,by decide⟩ = (⟨27889743061,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2007,by decide⟩ = (⟨16140081,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2007_0_0j0
  · exact n2007_0_0j1
  · exact n2007_0_0j2
  · exact n2007_0_0j3
  · exact n2007_0_0j4
  · exact n2007_0_0j5
  · exact n2007_0_0j6
  · exact n2007_0_0j7
  · exact n2007_0_0j8
  · exact n2007_0_0j9
  · exact n2007_0_0j10
private theorem n2008_0_0j0 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t0
private theorem n2008_0_0j1 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t1
private theorem n2008_0_0j2 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t2
private theorem n2008_0_0j3 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t3
private theorem n2008_0_0j5 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t5
private theorem n2008_0_0j6 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2008_0_0v (fun _ => activeSpan123) n2008_0_0t6
private theorem n2008_0_0j7 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t7
private theorem n2008_0_0j8 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t8
private theorem n2008_0_0j9 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2008_0_0v (by simp) n2008_0_0t9
private theorem n2008_0_0j4 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2008_valid endpointValue2009_valid endpointPass2008_4
private theorem n2008_0_0j10 : SpanFeatureComponent (atomOwner ⟨2008,by decide⟩) 123 (⟨16140081,26214400,by decide,by decide⟩ : ℚ) (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2008_valid endpointValue2009_valid endpointPass2008_10
theorem atomReplay2008 : Numerics.SpanFeatureBounds (atomOwner ⟨2008,by decide⟩) (atomSpan ⟨2008,by decide⟩) (atomLeft ⟨2008,by decide⟩) (atomRight ⟨2008,by decide⟩) := by
  have hs : atomSpan ⟨2008,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2008,by decide⟩ = (⟨16140081,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2008,by decide⟩ = (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2008_0_0j0
  · exact n2008_0_0j1
  · exact n2008_0_0j2
  · exact n2008_0_0j3
  · exact n2008_0_0j4
  · exact n2008_0_0j5
  · exact n2008_0_0j6
  · exact n2008_0_0j7
  · exact n2008_0_0j8
  · exact n2008_0_0j9
  · exact n2008_0_0j10
private theorem n2009_0_0j0 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t0
private theorem n2009_0_0j1 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t1
private theorem n2009_0_0j2 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t2
private theorem n2009_0_0j3 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t3
private theorem n2009_0_0j5 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t5
private theorem n2009_0_0j6 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2009_0_0v (fun _ => activeSpan123) n2009_0_0t6
private theorem n2009_0_0j7 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t7
private theorem n2009_0_0j8 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t8
private theorem n2009_0_0j9 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2009_0_0v (by simp) n2009_0_0t9
private theorem n2009_0_0j4 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2009_valid endpointValue2010_valid endpointPass2009_4
private theorem n2009_0_0j10 : SpanFeatureComponent (atomOwner ⟨2009,by decide⟩) 123 (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2009_valid endpointValue2010_valid endpointPass2009_10
theorem atomReplay2009 : Numerics.SpanFeatureBounds (atomOwner ⟨2009,by decide⟩) (atomSpan ⟨2009,by decide⟩) (atomLeft ⟨2009,by decide⟩) (atomRight ⟨2009,by decide⟩) := by
  have hs : atomSpan ⟨2009,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2009,by decide⟩ = (⟨27890378099,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2009,by decide⟩ = (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2009_0_0j0
  · exact n2009_0_0j1
  · exact n2009_0_0j2
  · exact n2009_0_0j3
  · exact n2009_0_0j4
  · exact n2009_0_0j5
  · exact n2009_0_0j6
  · exact n2009_0_0j7
  · exact n2009_0_0j8
  · exact n2009_0_0j9
  · exact n2009_0_0j10
private theorem n2010_0_0j0 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t0
private theorem n2010_0_0j1 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t1
private theorem n2010_0_0j2 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t2
private theorem n2010_0_0j3 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t3
private theorem n2010_0_0j5 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t5
private theorem n2010_0_0j6 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2010_0_0v (fun _ => activeSpan123) n2010_0_0t6
private theorem n2010_0_0j7 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t7
private theorem n2010_0_0j8 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t8
private theorem n2010_0_0j9 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2010_0_0v (by simp) n2010_0_0t9
private theorem n2010_0_0j4 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2010_valid endpointValue2011_valid endpointPass2010_4
private theorem n2010_0_0j10 : SpanFeatureComponent (atomOwner ⟨2010,by decide⟩) 123 (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2010_valid endpointValue2011_valid endpointPass2010_10
theorem atomReplay2010 : Numerics.SpanFeatureBounds (atomOwner ⟨2010,by decide⟩) (atomSpan ⟨2010,by decide⟩) (atomLeft ⟨2010,by decide⟩) (atomRight ⟨2010,by decide⟩) := by
  have hs : atomSpan ⟨2010,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2010,by decide⟩ = (⟨3486337181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2010,by decide⟩ = (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2010_0_0j0
  · exact n2010_0_0j1
  · exact n2010_0_0j2
  · exact n2010_0_0j3
  · exact n2010_0_0j4
  · exact n2010_0_0j5
  · exact n2010_0_0j6
  · exact n2010_0_0j7
  · exact n2010_0_0j8
  · exact n2010_0_0j9
  · exact n2010_0_0j10
private theorem n2011_0_0j0 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t0
private theorem n2011_0_0j1 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t1
private theorem n2011_0_0j2 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t2
private theorem n2011_0_0j3 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t3
private theorem n2011_0_0j5 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t5
private theorem n2011_0_0j6 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2011_0_0v (fun _ => activeSpan123) n2011_0_0t6
private theorem n2011_0_0j7 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t7
private theorem n2011_0_0j8 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t8
private theorem n2011_0_0j9 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2011_0_0v (by simp) n2011_0_0t9
private theorem n2011_0_0j4 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2011_valid endpointValue2012_valid endpointPass2011_4
private theorem n2011_0_0j10 : SpanFeatureComponent (atomOwner ⟨2011,by decide⟩) 123 (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) (⟨54475273,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2011_valid endpointValue2012_valid endpointPass2011_10
theorem atomReplay2011 : Numerics.SpanFeatureBounds (atomOwner ⟨2011,by decide⟩) (atomSpan ⟨2011,by decide⟩) (atomLeft ⟨2011,by decide⟩) (atomRight ⟨2011,by decide⟩) := by
  have hs : atomSpan ⟨2011,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2011,by decide⟩ = (⟨1033000667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2011,by decide⟩ = (⟨54475273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2011_0_0j0
  · exact n2011_0_0j1
  · exact n2011_0_0j2
  · exact n2011_0_0j3
  · exact n2011_0_0j4
  · exact n2011_0_0j5
  · exact n2011_0_0j6
  · exact n2011_0_0j7
  · exact n2011_0_0j8
  · exact n2011_0_0j9
  · exact n2011_0_0j10
private theorem n2012_0_0j0 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t0
private theorem n2012_0_0j1 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t1
private theorem n2012_0_0j2 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t2
private theorem n2012_0_0j3 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t3
private theorem n2012_0_0j5 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t5
private theorem n2012_0_0j6 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2012_0_0v (fun _ => activeSpan123) n2012_0_0t6
private theorem n2012_0_0j7 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t7
private theorem n2012_0_0j8 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t8
private theorem n2012_0_0j9 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2012_0_0v (by simp) n2012_0_0t9
private theorem n2012_0_0j4 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2012_valid endpointValue2013_valid endpointPass2012_4
private theorem n2012_0_0j10 : SpanFeatureComponent (atomOwner ⟨2012,by decide⟩) 123 (⟨54475273,88473600,by decide,by decide⟩ : ℚ) (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2012_valid endpointValue2013_valid endpointPass2012_10
theorem atomReplay2012 : Numerics.SpanFeatureBounds (atomOwner ⟨2012,by decide⟩) (atomSpan ⟨2012,by decide⟩) (atomLeft ⟨2012,by decide⟩) (atomRight ⟨2012,by decide⟩) := by
  have hs : atomSpan ⟨2012,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2012,by decide⟩ = (⟨54475273,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2012,by decide⟩ = (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2012_0_0j0
  · exact n2012_0_0j1
  · exact n2012_0_0j2
  · exact n2012_0_0j3
  · exact n2012_0_0j4
  · exact n2012_0_0j5
  · exact n2012_0_0j6
  · exact n2012_0_0j7
  · exact n2012_0_0j8
  · exact n2012_0_0j9
  · exact n2012_0_0j10
private theorem n2013_0_0j0 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t0
private theorem n2013_0_0j1 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t1
private theorem n2013_0_0j2 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t2
private theorem n2013_0_0j3 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t3
private theorem n2013_0_0j5 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t5
private theorem n2013_0_0j6 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2013_0_0v (fun _ => activeSpan123) n2013_0_0t6
private theorem n2013_0_0j7 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t7
private theorem n2013_0_0j8 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t8
private theorem n2013_0_0j9 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2013_0_0v (by simp) n2013_0_0t9
private theorem n2013_0_0j4 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2013_valid endpointValue2014_valid endpointPass2013_4
private theorem n2013_0_0j10 : SpanFeatureComponent (atomOwner ⟨2013,by decide⟩) 123 (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) (⟨129129569,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2013_valid endpointValue2014_valid endpointPass2013_10
theorem atomReplay2013 : Numerics.SpanFeatureBounds (atomOwner ⟨2013,by decide⟩) (atomSpan ⟨2013,by decide⟩) (atomLeft ⟨2013,by decide⟩) (atomRight ⟨2013,by decide⟩) := by
  have hs : atomSpan ⟨2013,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2013,by decide⟩ = (⟨27891662743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2013,by decide⟩ = (⟨129129569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2013_0_0j0
  · exact n2013_0_0j1
  · exact n2013_0_0j2
  · exact n2013_0_0j3
  · exact n2013_0_0j4
  · exact n2013_0_0j5
  · exact n2013_0_0j6
  · exact n2013_0_0j7
  · exact n2013_0_0j8
  · exact n2013_0_0j9
  · exact n2013_0_0j10
private theorem n2014_0_0j0 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t0
private theorem n2014_0_0j1 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t1
private theorem n2014_0_0j2 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t2
private theorem n2014_0_0j3 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t3
private theorem n2014_0_0j5 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t5
private theorem n2014_0_0j6 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2014_0_0v (fun _ => activeSpan123) n2014_0_0t6
private theorem n2014_0_0j7 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t7
private theorem n2014_0_0j8 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t8
private theorem n2014_0_0j9 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2014_0_0v (by simp) n2014_0_0t9
private theorem n2014_0_0j4 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2014_valid endpointValue2015_valid endpointPass2014_4
private theorem n2014_0_0j10 : SpanFeatureComponent (atomOwner ⟨2014,by decide⟩) 123 (⟨129129569,209715200,by decide,by decide⟩ : ℚ) (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2014_valid endpointValue2015_valid endpointPass2014_10
theorem atomReplay2014 : Numerics.SpanFeatureBounds (atomOwner ⟨2014,by decide⟩) (atomSpan ⟨2014,by decide⟩) (atomLeft ⟨2014,by decide⟩) (atomRight ⟨2014,by decide⟩) := by
  have hs : atomSpan ⟨2014,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2014,by decide⟩ = (⟨129129569,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2014,by decide⟩ = (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2014_0_0j0
  · exact n2014_0_0j1
  · exact n2014_0_0j2
  · exact n2014_0_0j3
  · exact n2014_0_0j4
  · exact n2014_0_0j5
  · exact n2014_0_0j6
  · exact n2014_0_0j7
  · exact n2014_0_0j8
  · exact n2014_0_0j9
  · exact n2014_0_0j10
private theorem n2015_0_0j0 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t0
private theorem n2015_0_0j1 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t1
private theorem n2015_0_0j2 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t2
private theorem n2015_0_0j3 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t3
private theorem n2015_0_0j5 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t5
private theorem n2015_0_0j6 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2015_0_0v (fun _ => activeSpan123) n2015_0_0t6
private theorem n2015_0_0j7 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t7
private theorem n2015_0_0j8 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t8
private theorem n2015_0_0j9 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2015_0_0v (by simp) n2015_0_0t9
private theorem n2015_0_0j4 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2015_valid endpointValue2016_valid endpointPass2015_4
private theorem n2015_0_0j10 : SpanFeatureComponent (atomOwner ⟨2015,by decide⟩) 123 (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) (⟨435822481,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2015_valid endpointValue2016_valid endpointPass2015_10
theorem atomReplay2015 : Numerics.SpanFeatureBounds (atomOwner ⟨2015,by decide⟩) (atomSpan ⟨2015,by decide⟩) (atomLeft ⟨2015,by decide⟩) (atomRight ⟨2015,by decide⟩) := by
  have hs : atomSpan ⟨2015,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2015,by decide⟩ = (⟨27892312253,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2015,by decide⟩ = (⟨435822481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2015_0_0j0
  · exact n2015_0_0j1
  · exact n2015_0_0j2
  · exact n2015_0_0j3
  · exact n2015_0_0j4
  · exact n2015_0_0j5
  · exact n2015_0_0j6
  · exact n2015_0_0j7
  · exact n2015_0_0j8
  · exact n2015_0_0j9
  · exact n2015_0_0j10

theorem replayPart62 : CoversIndices AtomReplayed 1984 2016 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1984 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1984
  · intro h
    exact atomReplay1985
  · intro h
    exact atomReplay1986
  · intro h
    exact atomReplay1987
  · intro h
    exact atomReplay1988
  · intro h
    exact atomReplay1989
  · intro h
    exact atomReplay1990
  · intro h
    exact atomReplay1991
  · intro h
    exact atomReplay1992
  · intro h
    exact atomReplay1993
  · intro h
    exact atomReplay1994
  · intro h
    exact atomReplay1995
  · intro h
    exact atomReplay1996
  · intro h
    exact atomReplay1997
  · intro h
    exact atomReplay1998
  · intro h
    exact atomReplay1999
  · intro h
    exact atomReplay2000
  · intro h
    exact atomReplay2001
  · intro h
    exact atomReplay2002
  · intro h
    exact atomReplay2003
  · intro h
    exact atomReplay2004
  · intro h
    exact atomReplay2005
  · intro h
    exact atomReplay2006
  · intro h
    exact atomReplay2007
  · intro h
    exact atomReplay2008
  · intro h
    exact atomReplay2009
  · intro h
    exact atomReplay2010
  · intro h
    exact atomReplay2011
  · intro h
    exact atomReplay2012
  · intro h
    exact atomReplay2013
  · intro h
    exact atomReplay2014
  · intro h
    exact atomReplay2015
end Frankl.CertificateFeature
