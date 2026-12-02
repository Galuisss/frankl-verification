import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part060
import Frankl.CertificateFeatureReplay.Part058
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1920_0_0j0 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t0
private theorem n1920_0_0j1 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t1
private theorem n1920_0_0j2 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t2
private theorem n1920_0_0j3 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t3
private theorem n1920_0_0j5 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t5
private theorem n1920_0_0j6 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1920_0_0v (fun _ => activeSpan123) n1920_0_0t6
private theorem n1920_0_0j7 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t7
private theorem n1920_0_0j8 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t8
private theorem n1920_0_0j9 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1920_0_0v (by simp) n1920_0_0t9
private theorem n1920_0_0j4 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1920_valid endpointValue1921_valid endpointPass1920_4
private theorem n1920_0_0j10 : SpanFeatureComponent (atomOwner ⟨1920,by decide⟩) 123 (⟨435430297,707788800,by decide,by decide⟩ : ℚ) (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1920_valid endpointValue1921_valid endpointPass1920_10
theorem atomReplay1920 : Numerics.SpanFeatureBounds (atomOwner ⟨1920,by decide⟩) (atomSpan ⟨1920,by decide⟩) (atomLeft ⟨1920,by decide⟩) (atomRight ⟨1920,by decide⟩) := by
  have hs : atomSpan ⟨1920,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1920,by decide⟩ = (⟨435430297,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1920,by decide⟩ = (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1920_0_0j0
  · exact n1920_0_0j1
  · exact n1920_0_0j2
  · exact n1920_0_0j3
  · exact n1920_0_0j4
  · exact n1920_0_0j5
  · exact n1920_0_0j6
  · exact n1920_0_0j7
  · exact n1920_0_0j8
  · exact n1920_0_0j9
  · exact n1920_0_0j10
private theorem n1921_0_0j0 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t0
private theorem n1921_0_0j1 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t1
private theorem n1921_0_0j2 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t2
private theorem n1921_0_0j3 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t3
private theorem n1921_0_0j5 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t5
private theorem n1921_0_0j6 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1921_0_0v (fun _ => activeSpan123) n1921_0_0t6
private theorem n1921_0_0j7 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t7
private theorem n1921_0_0j8 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t8
private theorem n1921_0_0j9 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1921_0_0v (by simp) n1921_0_0t9
private theorem n1921_0_0j4 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1921_valid endpointValue1922_valid endpointPass1921_4
private theorem n1921_0_0j10 : SpanFeatureComponent (atomOwner ⟨1921,by decide⟩) 123 (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1921_valid endpointValue1922_valid endpointPass1921_10
theorem atomReplay1921 : Numerics.SpanFeatureBounds (atomOwner ⟨1921,by decide⟩) (atomSpan ⟨1921,by decide⟩) (atomLeft ⟨1921,by decide⟩) (atomRight ⟨1921,by decide⟩) := by
  have hs : atomSpan ⟨1921,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1921,by decide⟩ = (⟨1032138017,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1921,by decide⟩ = (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1921_0_0j0
  · exact n1921_0_0j1
  · exact n1921_0_0j2
  · exact n1921_0_0j3
  · exact n1921_0_0j4
  · exact n1921_0_0j5
  · exact n1921_0_0j6
  · exact n1921_0_0j7
  · exact n1921_0_0j8
  · exact n1921_0_0j9
  · exact n1921_0_0j10
private theorem n1922_0_0j0 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t0
private theorem n1922_0_0j1 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t1
private theorem n1922_0_0j2 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t2
private theorem n1922_0_0j3 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t3
private theorem n1922_0_0j5 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t5
private theorem n1922_0_0j6 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1922_0_0v (fun _ => activeSpan123) n1922_0_0t6
private theorem n1922_0_0j7 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t7
private theorem n1922_0_0j8 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t8
private theorem n1922_0_0j9 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1922_0_0v (by simp) n1922_0_0t9
private theorem n1922_0_0j4 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1922_valid endpointValue1923_valid endpointPass1922_4
private theorem n1922_0_0j10 : SpanFeatureComponent (atomOwner ⟨1922,by decide⟩) 123 (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1922_valid endpointValue1923_valid endpointPass1922_10
theorem atomReplay1922 : Numerics.SpanFeatureBounds (atomOwner ⟨1922,by decide⟩) (atomSpan ⟨1922,by decide⟩) (atomLeft ⟨1922,by decide⟩) (atomRight ⟨1922,by decide⟩) := by
  have hs : atomSpan ⟨1922,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1922,by decide⟩ = (⟨3483489457,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1922,by decide⟩ = (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1922_0_0j0
  · exact n1922_0_0j1
  · exact n1922_0_0j2
  · exact n1922_0_0j3
  · exact n1922_0_0j4
  · exact n1922_0_0j5
  · exact n1922_0_0j6
  · exact n1922_0_0j7
  · exact n1922_0_0j8
  · exact n1922_0_0j9
  · exact n1922_0_0j10
private theorem n1923_0_0j0 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t0
private theorem n1923_0_0j1 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t1
private theorem n1923_0_0j2 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t2
private theorem n1923_0_0j3 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t3
private theorem n1923_0_0j5 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t5
private theorem n1923_0_0j6 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1923_0_0v (fun _ => activeSpan123) n1923_0_0t6
private theorem n1923_0_0j7 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t7
private theorem n1923_0_0j8 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t8
private theorem n1923_0_0j9 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1923_0_0v (by simp) n1923_0_0t9
private theorem n1923_0_0j4 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1923_valid endpointValue1924_valid endpointPass1923_4
private theorem n1923_0_0j10 : SpanFeatureComponent (atomOwner ⟨1923,by decide⟩) 123 (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) (⟨31499,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1923_valid endpointValue1924_valid endpointPass1923_10
theorem atomReplay1923 : Numerics.SpanFeatureBounds (atomOwner ⟨1923,by decide⟩) (atomSpan ⟨1923,by decide⟩) (atomLeft ⟨1923,by decide⟩) (atomRight ⟨1923,by decide⟩) := by
  have hs : atomSpan ⟨1923,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1923,by decide⟩ = (⟨27868106593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1923,by decide⟩ = (⟨31499,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1923_0_0j0
  · exact n1923_0_0j1
  · exact n1923_0_0j2
  · exact n1923_0_0j3
  · exact n1923_0_0j4
  · exact n1923_0_0j5
  · exact n1923_0_0j6
  · exact n1923_0_0j7
  · exact n1923_0_0j8
  · exact n1923_0_0j9
  · exact n1923_0_0j10
private theorem n1924_0_0j0 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t0
private theorem n1924_0_0j1 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t1
private theorem n1924_0_0j2 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t2
private theorem n1924_0_0j3 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t3
private theorem n1924_0_0j5 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t5
private theorem n1924_0_0j6 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1924_0_0v (fun _ => activeSpan123) n1924_0_0t6
private theorem n1924_0_0j7 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t7
private theorem n1924_0_0j8 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t8
private theorem n1924_0_0j9 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1924_0_0v (by simp) n1924_0_0t9
private theorem n1924_0_0j4 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1924_valid endpointValue1925_valid endpointPass1924_4
private theorem n1924_0_0j10 : SpanFeatureComponent (atomOwner ⟨1924,by decide⟩) 123 (⟨31499,51200,by decide,by decide⟩ : ℚ) (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1924_valid endpointValue1925_valid endpointPass1924_10
theorem atomReplay1924 : Numerics.SpanFeatureBounds (atomOwner ⟨1924,by decide⟩) (atomSpan ⟨1924,by decide⟩) (atomLeft ⟨1924,by decide⟩) (atomRight ⟨1924,by decide⟩) := by
  have hs : atomSpan ⟨1924,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1924,by decide⟩ = (⟨31499,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1924,by decide⟩ = (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1924_0_0j0
  · exact n1924_0_0j1
  · exact n1924_0_0j2
  · exact n1924_0_0j3
  · exact n1924_0_0j4
  · exact n1924_0_0j5
  · exact n1924_0_0j6
  · exact n1924_0_0j7
  · exact n1924_0_0j8
  · exact n1924_0_0j9
  · exact n1924_0_0j10
private theorem n1925_0_0j0 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t0
private theorem n1925_0_0j1 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t1
private theorem n1925_0_0j2 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t2
private theorem n1925_0_0j3 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t3
private theorem n1925_0_0j5 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t5
private theorem n1925_0_0j6 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1925_0_0v (fun _ => activeSpan123) n1925_0_0t6
private theorem n1925_0_0j7 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t7
private theorem n1925_0_0j8 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t8
private theorem n1925_0_0j9 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1925_0_0v (by simp) n1925_0_0t9
private theorem n1925_0_0j4 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1925_valid endpointValue1926_valid endpointPass1925_4
private theorem n1925_0_0j10 : SpanFeatureComponent (atomOwner ⟨1925,by decide⟩) 123 (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1925_valid endpointValue1926_valid endpointPass1925_10
theorem atomReplay1925 : Numerics.SpanFeatureBounds (atomOwner ⟨1925,by decide⟩) (atomSpan ⟨1925,by decide⟩) (atomLeft ⟨1925,by decide⟩) (atomRight ⟨1925,by decide⟩) := by
  have hs : atomSpan ⟨1925,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1925,by decide⟩ = (⟨27868493663,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1925,by decide⟩ = (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1925_0_0j0
  · exact n1925_0_0j1
  · exact n1925_0_0j2
  · exact n1925_0_0j3
  · exact n1925_0_0j4
  · exact n1925_0_0j5
  · exact n1925_0_0j6
  · exact n1925_0_0j7
  · exact n1925_0_0j8
  · exact n1925_0_0j9
  · exact n1925_0_0j10
private theorem n1926_0_0j0 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t0
private theorem n1926_0_0j1 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t1
private theorem n1926_0_0j2 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t2
private theorem n1926_0_0j3 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t3
private theorem n1926_0_0j5 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t5
private theorem n1926_0_0j6 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1926_0_0v (fun _ => activeSpan123) n1926_0_0t6
private theorem n1926_0_0j7 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t7
private theorem n1926_0_0j8 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t8
private theorem n1926_0_0j9 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1926_0_0v (by simp) n1926_0_0t9
private theorem n1926_0_0j4 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1926_valid endpointValue1927_valid endpointPass1926_4
private theorem n1926_0_0j10 : SpanFeatureComponent (atomOwner ⟨1926,by decide⟩) 123 (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1926_valid endpointValue1927_valid endpointPass1926_10
theorem atomReplay1926 : Numerics.SpanFeatureBounds (atomOwner ⟨1926,by decide⟩) (atomSpan ⟨1926,by decide⟩) (atomLeft ⟨1926,by decide⟩) (atomRight ⟨1926,by decide⟩) := by
  have hs : atomSpan ⟨1926,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1926,by decide⟩ = (⟨3483586223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1926,by decide⟩ = (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1926_0_0j0
  · exact n1926_0_0j1
  · exact n1926_0_0j2
  · exact n1926_0_0j3
  · exact n1926_0_0j4
  · exact n1926_0_0j5
  · exact n1926_0_0j6
  · exact n1926_0_0j7
  · exact n1926_0_0j8
  · exact n1926_0_0j9
  · exact n1926_0_0j10
private theorem n1927_0_0j0 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t0
private theorem n1927_0_0j1 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t1
private theorem n1927_0_0j2 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t2
private theorem n1927_0_0j3 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t3
private theorem n1927_0_0j5 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t5
private theorem n1927_0_0j6 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1927_0_0v (fun _ => activeSpan123) n1927_0_0t6
private theorem n1927_0_0j7 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t7
private theorem n1927_0_0j8 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t8
private theorem n1927_0_0j9 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1927_0_0v (by simp) n1927_0_0t9
private theorem n1927_0_0j4 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1927_valid endpointValue1928_valid endpointPass1927_4
private theorem n1927_0_0j10 : SpanFeatureComponent (atomOwner ⟨1927,by decide⟩) 123 (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) (⟨435454487,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1927_valid endpointValue1928_valid endpointPass1927_10
theorem atomReplay1927 : Numerics.SpanFeatureBounds (atomOwner ⟨1927,by decide⟩) (atomSpan ⟨1927,by decide⟩) (atomLeft ⟨1927,by decide⟩) (atomRight ⟨1927,by decide⟩) := by
  have hs : atomSpan ⟨1927,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1927,by decide⟩ = (⟨1032181023,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1927,by decide⟩ = (⟨435454487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1927_0_0j0
  · exact n1927_0_0j1
  · exact n1927_0_0j2
  · exact n1927_0_0j3
  · exact n1927_0_0j4
  · exact n1927_0_0j5
  · exact n1927_0_0j6
  · exact n1927_0_0j7
  · exact n1927_0_0j8
  · exact n1927_0_0j9
  · exact n1927_0_0j10
private theorem n1928_0_0j0 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t0
private theorem n1928_0_0j1 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t1
private theorem n1928_0_0j2 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t2
private theorem n1928_0_0j3 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t3
private theorem n1928_0_0j5 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t5
private theorem n1928_0_0j6 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1928_0_0v (fun _ => activeSpan123) n1928_0_0t6
private theorem n1928_0_0j7 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t7
private theorem n1928_0_0j8 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t8
private theorem n1928_0_0j9 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1928_0_0v (by simp) n1928_0_0t9
private theorem n1928_0_0j4 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1928_valid endpointValue1929_valid endpointPass1928_4
private theorem n1928_0_0j10 : SpanFeatureComponent (atomOwner ⟨1928,by decide⟩) 123 (⟨435454487,707788800,by decide,by decide⟩ : ℚ) (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1928_valid endpointValue1929_valid endpointPass1928_10
theorem atomReplay1928 : Numerics.SpanFeatureBounds (atomOwner ⟨1928,by decide⟩) (atomSpan ⟨1928,by decide⟩) (atomLeft ⟨1928,by decide⟩) (atomRight ⟨1928,by decide⟩) := by
  have hs : atomSpan ⟨1928,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1928,by decide⟩ = (⟨435454487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1928,by decide⟩ = (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1928_0_0j0
  · exact n1928_0_0j1
  · exact n1928_0_0j2
  · exact n1928_0_0j3
  · exact n1928_0_0j4
  · exact n1928_0_0j5
  · exact n1928_0_0j6
  · exact n1928_0_0j7
  · exact n1928_0_0j8
  · exact n1928_0_0j9
  · exact n1928_0_0j10
private theorem n1929_0_0j0 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t0
private theorem n1929_0_0j1 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t1
private theorem n1929_0_0j2 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t2
private theorem n1929_0_0j3 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t3
private theorem n1929_0_0j5 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t5
private theorem n1929_0_0j6 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1929_0_0v (fun _ => activeSpan123) n1929_0_0t6
private theorem n1929_0_0j7 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t7
private theorem n1929_0_0j8 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t8
private theorem n1929_0_0j9 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1929_0_0v (by simp) n1929_0_0t9
private theorem n1929_0_0j4 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1929_valid endpointValue1930_valid endpointPass1929_4
private theorem n1929_0_0j10 : SpanFeatureComponent (atomOwner ⟨1929,by decide⟩) 123 (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) (⟨129025423,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1929_valid endpointValue1930_valid endpointPass1929_10
theorem atomReplay1929 : Numerics.SpanFeatureBounds (atomOwner ⟨1929,by decide⟩) (atomSpan ⟨1929,by decide⟩) (atomLeft ⟨1929,by decide⟩) (atomRight ⟨1929,by decide⟩) := by
  have hs : atomSpan ⟨1929,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1929,by decide⟩ = (⟨27869288419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1929,by decide⟩ = (⟨129025423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1929_0_0j0
  · exact n1929_0_0j1
  · exact n1929_0_0j2
  · exact n1929_0_0j3
  · exact n1929_0_0j4
  · exact n1929_0_0j5
  · exact n1929_0_0j6
  · exact n1929_0_0j7
  · exact n1929_0_0j8
  · exact n1929_0_0j9
  · exact n1929_0_0j10
private theorem n1930_0_0j0 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t0
private theorem n1930_0_0j1 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t1
private theorem n1930_0_0j2 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t2
private theorem n1930_0_0j3 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t3
private theorem n1930_0_0j5 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t5
private theorem n1930_0_0j6 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1930_0_0v (fun _ => activeSpan123) n1930_0_0t6
private theorem n1930_0_0j7 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t7
private theorem n1930_0_0j8 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t8
private theorem n1930_0_0j9 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1930_0_0v (by simp) n1930_0_0t9
private theorem n1930_0_0j4 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1930_valid endpointValue1931_valid endpointPass1930_4
private theorem n1930_0_0j10 : SpanFeatureComponent (atomOwner ⟨1930,by decide⟩) 123 (⟨129025423,209715200,by decide,by decide⟩ : ℚ) (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1930_valid endpointValue1931_valid endpointPass1930_10
theorem atomReplay1930 : Numerics.SpanFeatureBounds (atomOwner ⟨1930,by decide⟩) (atomSpan ⟨1930,by decide⟩) (atomLeft ⟨1930,by decide⟩) (atomRight ⟨1930,by decide⟩) := by
  have hs : atomSpan ⟨1930,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1930,by decide⟩ = (⟨129025423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1930,by decide⟩ = (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1930_0_0j0
  · exact n1930_0_0j1
  · exact n1930_0_0j2
  · exact n1930_0_0j3
  · exact n1930_0_0j4
  · exact n1930_0_0j5
  · exact n1930_0_0j6
  · exact n1930_0_0j7
  · exact n1930_0_0j8
  · exact n1930_0_0j9
  · exact n1930_0_0j10
private theorem n1931_0_0j0 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t0
private theorem n1931_0_0j1 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t1
private theorem n1931_0_0j2 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t2
private theorem n1931_0_0j3 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t3
private theorem n1931_0_0j5 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t5
private theorem n1931_0_0j6 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1931_0_0v (fun _ => activeSpan123) n1931_0_0t6
private theorem n1931_0_0j7 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t7
private theorem n1931_0_0j8 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t8
private theorem n1931_0_0j9 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1931_0_0v (by simp) n1931_0_0t9
private theorem n1931_0_0j4 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1931_valid endpointValue1932_valid endpointPass1931_4
private theorem n1931_0_0j10 : SpanFeatureComponent (atomOwner ⟨1931,by decide⟩) 123 (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) (⟨54433403,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1931_valid endpointValue1932_valid endpointPass1931_10
theorem atomReplay1931 : Numerics.SpanFeatureBounds (atomOwner ⟨1931,by decide⟩) (atomSpan ⟨1931,by decide⟩) (atomLeft ⟨1931,by decide⟩) (atomRight ⟨1931,by decide⟩) := by
  have hs : atomSpan ⟨1931,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1931,by decide⟩ = (⟨27869696009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1931,by decide⟩ = (⟨54433403,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1931_0_0j0
  · exact n1931_0_0j1
  · exact n1931_0_0j2
  · exact n1931_0_0j3
  · exact n1931_0_0j4
  · exact n1931_0_0j5
  · exact n1931_0_0j6
  · exact n1931_0_0j7
  · exact n1931_0_0j8
  · exact n1931_0_0j9
  · exact n1931_0_0j10
private theorem n1932_0_0j0 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t0
private theorem n1932_0_0j1 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t1
private theorem n1932_0_0j2 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t2
private theorem n1932_0_0j3 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t3
private theorem n1932_0_0j5 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t5
private theorem n1932_0_0j6 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1932_0_0v (fun _ => activeSpan123) n1932_0_0t6
private theorem n1932_0_0j7 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t7
private theorem n1932_0_0j8 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t8
private theorem n1932_0_0j9 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1932_0_0v (by simp) n1932_0_0t9
private theorem n1932_0_0j4 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1932_valid endpointValue1933_valid endpointPass1932_4
private theorem n1932_0_0j10 : SpanFeatureComponent (atomOwner ⟨1932,by decide⟩) 123 (⟨54433403,88473600,by decide,by decide⟩ : ℚ) (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1932_valid endpointValue1933_valid endpointPass1932_10
theorem atomReplay1932 : Numerics.SpanFeatureBounds (atomOwner ⟨1932,by decide⟩) (atomSpan ⟨1932,by decide⟩) (atomLeft ⟨1932,by decide⟩) (atomRight ⟨1932,by decide⟩) := by
  have hs : atomSpan ⟨1932,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1932,by decide⟩ = (⟨54433403,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1932,by decide⟩ = (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1932_0_0j0
  · exact n1932_0_0j1
  · exact n1932_0_0j2
  · exact n1932_0_0j3
  · exact n1932_0_0j4
  · exact n1932_0_0j5
  · exact n1932_0_0j6
  · exact n1932_0_0j7
  · exact n1932_0_0j8
  · exact n1932_0_0j9
  · exact n1932_0_0j10
private theorem n1933_0_0j0 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t0
private theorem n1933_0_0j1 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t1
private theorem n1933_0_0j2 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t2
private theorem n1933_0_0j3 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t3
private theorem n1933_0_0j5 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t5
private theorem n1933_0_0j6 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1933_0_0v (fun _ => activeSpan123) n1933_0_0t6
private theorem n1933_0_0j7 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t7
private theorem n1933_0_0j8 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t8
private theorem n1933_0_0j9 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1933_0_0v (by simp) n1933_0_0t9
private theorem n1933_0_0j4 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1933_valid endpointValue1934_valid endpointPass1933_4
private theorem n1933_0_0j10 : SpanFeatureComponent (atomOwner ⟨1933,by decide⟩) 123 (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1933_valid endpointValue1934_valid endpointPass1933_10
theorem atomReplay1933 : Numerics.SpanFeatureBounds (atomOwner ⟨1933,by decide⟩) (atomSpan ⟨1933,by decide⟩) (atomLeft ⟨1933,by decide⟩) (atomRight ⟨1933,by decide⟩) := by
  have hs : atomSpan ⟨1933,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1933,by decide⟩ = (⟨1032226309,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1933,by decide⟩ = (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1933_0_0j0
  · exact n1933_0_0j1
  · exact n1933_0_0j2
  · exact n1933_0_0j3
  · exact n1933_0_0j4
  · exact n1933_0_0j5
  · exact n1933_0_0j6
  · exact n1933_0_0j7
  · exact n1933_0_0j8
  · exact n1933_0_0j9
  · exact n1933_0_0j10
private theorem n1934_0_0j0 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t0
private theorem n1934_0_0j1 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t1
private theorem n1934_0_0j2 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t2
private theorem n1934_0_0j3 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t3
private theorem n1934_0_0j5 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t5
private theorem n1934_0_0j6 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1934_0_0v (fun _ => activeSpan123) n1934_0_0t6
private theorem n1934_0_0j7 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t7
private theorem n1934_0_0j8 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t8
private theorem n1934_0_0j9 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1934_0_0v (by simp) n1934_0_0t9
private theorem n1934_0_0j4 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1934_valid endpointValue1935_valid endpointPass1934_4
private theorem n1934_0_0j10 : SpanFeatureComponent (atomOwner ⟨1934,by decide⟩) 123 (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1934_valid endpointValue1935_valid endpointPass1934_10
theorem atomReplay1934 : Numerics.SpanFeatureBounds (atomOwner ⟨1934,by decide⟩) (atomSpan ⟨1934,by decide⟩) (atomLeft ⟨1934,by decide⟩) (atomRight ⟨1934,by decide⟩) := by
  have hs : atomSpan ⟨1934,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1934,by decide⟩ = (⟨3483790003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1934,by decide⟩ = (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1934_0_0j0
  · exact n1934_0_0j1
  · exact n1934_0_0j2
  · exact n1934_0_0j3
  · exact n1934_0_0j4
  · exact n1934_0_0j5
  · exact n1934_0_0j6
  · exact n1934_0_0j7
  · exact n1934_0_0j8
  · exact n1934_0_0j9
  · exact n1934_0_0j10
private theorem n1935_0_0j0 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t0
private theorem n1935_0_0j1 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t1
private theorem n1935_0_0j2 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t2
private theorem n1935_0_0j3 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t3
private theorem n1935_0_0j5 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t5
private theorem n1935_0_0j6 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1935_0_0v (fun _ => activeSpan123) n1935_0_0t6
private theorem n1935_0_0j7 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t7
private theorem n1935_0_0j8 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t8
private theorem n1935_0_0j9 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1935_0_0v (by simp) n1935_0_0t9
private theorem n1935_0_0j4 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1935_valid endpointValue1936_valid endpointPass1935_4
private theorem n1935_0_0j10 : SpanFeatureComponent (atomOwner ⟨1935,by decide⟩) 123 (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) (⟨16128903,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1935_valid endpointValue1936_valid endpointPass1935_10
theorem atomReplay1935 : Numerics.SpanFeatureBounds (atomOwner ⟨1935,by decide⟩) (atomSpan ⟨1935,by decide⟩) (atomLeft ⟨1935,by decide⟩) (atomRight ⟨1935,by decide⟩) := by
  have hs : atomSpan ⟨1935,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1935,by decide⟩ = (⟨27870531373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1935,by decide⟩ = (⟨16128903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1935_0_0j0
  · exact n1935_0_0j1
  · exact n1935_0_0j2
  · exact n1935_0_0j3
  · exact n1935_0_0j4
  · exact n1935_0_0j5
  · exact n1935_0_0j6
  · exact n1935_0_0j7
  · exact n1935_0_0j8
  · exact n1935_0_0j9
  · exact n1935_0_0j10
private theorem n1936_0_0j0 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t0
private theorem n1936_0_0j1 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t1
private theorem n1936_0_0j2 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t2
private theorem n1936_0_0j3 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t3
private theorem n1936_0_0j5 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t5
private theorem n1936_0_0j6 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1936_0_0v (fun _ => activeSpan123) n1936_0_0t6
private theorem n1936_0_0j7 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t7
private theorem n1936_0_0j8 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t8
private theorem n1936_0_0j9 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1936_0_0v (by simp) n1936_0_0t9
private theorem n1936_0_0j4 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1936_valid endpointValue1937_valid endpointPass1936_4
private theorem n1936_0_0j10 : SpanFeatureComponent (atomOwner ⟨1936,by decide⟩) 123 (⟨16128903,26214400,by decide,by decide⟩ : ℚ) (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1936_valid endpointValue1937_valid endpointPass1936_10
theorem atomReplay1936 : Numerics.SpanFeatureBounds (atomOwner ⟨1936,by decide⟩) (atomSpan ⟨1936,by decide⟩) (atomLeft ⟨1936,by decide⟩) (atomRight ⟨1936,by decide⟩) := by
  have hs : atomSpan ⟨1936,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1936,by decide⟩ = (⟨16128903,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1936,by decide⟩ = (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1936_0_0j0
  · exact n1936_0_0j1
  · exact n1936_0_0j2
  · exact n1936_0_0j3
  · exact n1936_0_0j4
  · exact n1936_0_0j5
  · exact n1936_0_0j6
  · exact n1936_0_0j7
  · exact n1936_0_0j8
  · exact n1936_0_0j9
  · exact n1936_0_0j10
private theorem n1937_0_0j0 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t0
private theorem n1937_0_0j1 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t1
private theorem n1937_0_0j2 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t2
private theorem n1937_0_0j3 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t3
private theorem n1937_0_0j5 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t5
private theorem n1937_0_0j6 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1937_0_0v (fun _ => activeSpan123) n1937_0_0t6
private theorem n1937_0_0j7 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t7
private theorem n1937_0_0j8 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t8
private theorem n1937_0_0j9 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1937_0_0v (by simp) n1937_0_0t9
private theorem n1937_0_0j4 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1937_valid endpointValue1938_valid endpointPass1937_4
private theorem n1937_0_0j10 : SpanFeatureComponent (atomOwner ⟨1937,by decide⟩) 123 (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1937_valid endpointValue1938_valid endpointPass1937_10
theorem atomReplay1937 : Numerics.SpanFeatureBounds (atomOwner ⟨1937,by decide⟩) (atomSpan ⟨1937,by decide⟩) (atomLeft ⟨1937,by decide⟩) (atomRight ⟨1937,by decide⟩) := by
  have hs : atomSpan ⟨1937,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1937,by decide⟩ = (⟨27870959051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1937,by decide⟩ = (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1937_0_0j0
  · exact n1937_0_0j1
  · exact n1937_0_0j2
  · exact n1937_0_0j3
  · exact n1937_0_0j4
  · exact n1937_0_0j5
  · exact n1937_0_0j6
  · exact n1937_0_0j7
  · exact n1937_0_0j8
  · exact n1937_0_0j9
  · exact n1937_0_0j10
private theorem n1938_0_0j0 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t0
private theorem n1938_0_0j1 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t1
private theorem n1938_0_0j2 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t2
private theorem n1938_0_0j3 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t3
private theorem n1938_0_0j5 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t5
private theorem n1938_0_0j6 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1938_0_0v (fun _ => activeSpan123) n1938_0_0t6
private theorem n1938_0_0j7 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t7
private theorem n1938_0_0j8 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t8
private theorem n1938_0_0j9 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1938_0_0v (by simp) n1938_0_0t9
private theorem n1938_0_0j4 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1938_valid endpointValue1939_valid endpointPass1938_4
private theorem n1938_0_0j10 : SpanFeatureComponent (atomOwner ⟨1938,by decide⟩) 123 (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1938_valid endpointValue1939_valid endpointPass1938_10
theorem atomReplay1938 : Numerics.SpanFeatureBounds (atomOwner ⟨1938,by decide⟩) (atomSpan ⟨1938,by decide⟩) (atomLeft ⟨1938,by decide⟩) (atomRight ⟨1938,by decide⟩) := by
  have hs : atomSpan ⟨1938,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1938,by decide⟩ = (⟨3483896921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1938,by decide⟩ = (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1938_0_0j0
  · exact n1938_0_0j1
  · exact n1938_0_0j2
  · exact n1938_0_0j3
  · exact n1938_0_0j4
  · exact n1938_0_0j5
  · exact n1938_0_0j6
  · exact n1938_0_0j7
  · exact n1938_0_0j8
  · exact n1938_0_0j9
  · exact n1938_0_0j10
private theorem n1939_0_0j0 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t0
private theorem n1939_0_0j1 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t1
private theorem n1939_0_0j2 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t2
private theorem n1939_0_0j3 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t3
private theorem n1939_0_0j5 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t5
private theorem n1939_0_0j6 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1939_0_0v (fun _ => activeSpan123) n1939_0_0t6
private theorem n1939_0_0j7 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t7
private theorem n1939_0_0j8 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t8
private theorem n1939_0_0j9 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1939_0_0v (by simp) n1939_0_0t9
private theorem n1939_0_0j4 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1939_valid endpointValue1940_valid endpointPass1939_4
private theorem n1939_0_0j10 : SpanFeatureComponent (atomOwner ⟨1939,by decide⟩) 123 (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) (⟨6804593,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1939_valid endpointValue1940_valid endpointPass1939_10
theorem atomReplay1939 : Numerics.SpanFeatureBounds (atomOwner ⟨1939,by decide⟩) (atomSpan ⟨1939,by decide⟩) (atomLeft ⟨1939,by decide⟩) (atomRight ⟨1939,by decide⟩) := by
  have hs : atomSpan ⟨1939,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1939,by decide⟩ = (⟨1032273827,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1939,by decide⟩ = (⟨6804593,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1939_0_0j0
  · exact n1939_0_0j1
  · exact n1939_0_0j2
  · exact n1939_0_0j3
  · exact n1939_0_0j4
  · exact n1939_0_0j5
  · exact n1939_0_0j6
  · exact n1939_0_0j7
  · exact n1939_0_0j8
  · exact n1939_0_0j9
  · exact n1939_0_0j10
private theorem n1940_0_0j0 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t0
private theorem n1940_0_0j1 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t1
private theorem n1940_0_0j2 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t2
private theorem n1940_0_0j3 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t3
private theorem n1940_0_0j5 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t5
private theorem n1940_0_0j6 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1940_0_0v (fun _ => activeSpan123) n1940_0_0t6
private theorem n1940_0_0j7 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t7
private theorem n1940_0_0j8 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t8
private theorem n1940_0_0j9 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1940_0_0v (by simp) n1940_0_0t9
private theorem n1940_0_0j4 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1940_valid endpointValue1941_valid endpointPass1940_4
private theorem n1940_0_0j10 : SpanFeatureComponent (atomOwner ⟨1940,by decide⟩) 123 (⟨6804593,11059200,by decide,by decide⟩ : ℚ) (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1940_valid endpointValue1941_valid endpointPass1940_10
theorem atomReplay1940 : Numerics.SpanFeatureBounds (atomOwner ⟨1940,by decide⟩) (atomSpan ⟨1940,by decide⟩) (atomLeft ⟨1940,by decide⟩) (atomRight ⟨1940,by decide⟩) := by
  have hs : atomSpan ⟨1940,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1940,by decide⟩ = (⟨6804593,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1940,by decide⟩ = (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1940_0_0j0
  · exact n1940_0_0j1
  · exact n1940_0_0j2
  · exact n1940_0_0j3
  · exact n1940_0_0j4
  · exact n1940_0_0j5
  · exact n1940_0_0j6
  · exact n1940_0_0j7
  · exact n1940_0_0j8
  · exact n1940_0_0j9
  · exact n1940_0_0j10
private theorem n1941_0_0j0 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t0
private theorem n1941_0_0j1 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t1
private theorem n1941_0_0j2 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t2
private theorem n1941_0_0j3 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t3
private theorem n1941_0_0j5 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t5
private theorem n1941_0_0j6 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1941_0_0v (fun _ => activeSpan123) n1941_0_0t6
private theorem n1941_0_0j7 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t7
private theorem n1941_0_0j8 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t8
private theorem n1941_0_0j9 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1941_0_0v (by simp) n1941_0_0t9
private theorem n1941_0_0j4 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1941_valid endpointValue1942_valid endpointPass1941_4
private theorem n1941_0_0j10 : SpanFeatureComponent (atomOwner ⟨1941,by decide⟩) 123 (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) (⟨129037301,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1941_valid endpointValue1942_valid endpointPass1941_10
theorem atomReplay1941 : Numerics.SpanFeatureBounds (atomOwner ⟨1941,by decide⟩) (atomSpan ⟨1941,by decide⟩) (atomLeft ⟨1941,by decide⟩) (atomRight ⟨1941,by decide⟩) := by
  have hs : atomSpan ⟨1941,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1941,by decide⟩ = (⟨27871834159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1941,by decide⟩ = (⟨129037301,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1941_0_0j0
  · exact n1941_0_0j1
  · exact n1941_0_0j2
  · exact n1941_0_0j3
  · exact n1941_0_0j4
  · exact n1941_0_0j5
  · exact n1941_0_0j6
  · exact n1941_0_0j7
  · exact n1941_0_0j8
  · exact n1941_0_0j9
  · exact n1941_0_0j10
private theorem n1942_0_0j0 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t0
private theorem n1942_0_0j1 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t1
private theorem n1942_0_0j2 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t2
private theorem n1942_0_0j3 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t3
private theorem n1942_0_0j5 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t5
private theorem n1942_0_0j6 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1942_0_0v (fun _ => activeSpan123) n1942_0_0t6
private theorem n1942_0_0j7 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t7
private theorem n1942_0_0j8 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t8
private theorem n1942_0_0j9 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1942_0_0v (by simp) n1942_0_0t9
private theorem n1942_0_0j4 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1942_valid endpointValue1943_valid endpointPass1942_4
private theorem n1942_0_0j10 : SpanFeatureComponent (atomOwner ⟨1942,by decide⟩) 123 (⟨129037301,209715200,by decide,by decide⟩ : ℚ) (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1942_valid endpointValue1943_valid endpointPass1942_10
theorem atomReplay1942 : Numerics.SpanFeatureBounds (atomOwner ⟨1942,by decide⟩) (atomSpan ⟨1942,by decide⟩) (atomLeft ⟨1942,by decide⟩) (atomRight ⟨1942,by decide⟩) := by
  have hs : atomSpan ⟨1942,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1942,by decide⟩ = (⟨129037301,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1942,by decide⟩ = (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1942_0_0j0
  · exact n1942_0_0j1
  · exact n1942_0_0j2
  · exact n1942_0_0j3
  · exact n1942_0_0j4
  · exact n1942_0_0j5
  · exact n1942_0_0j6
  · exact n1942_0_0j7
  · exact n1942_0_0j8
  · exact n1942_0_0j9
  · exact n1942_0_0j10
private theorem n1943_0_0j0 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t0
private theorem n1943_0_0j1 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t1
private theorem n1943_0_0j2 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t2
private theorem n1943_0_0j3 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t3
private theorem n1943_0_0j5 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t5
private theorem n1943_0_0j6 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1943_0_0v (fun _ => activeSpan123) n1943_0_0t6
private theorem n1943_0_0j7 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t7
private theorem n1943_0_0j8 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t8
private theorem n1943_0_0j9 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1943_0_0v (by simp) n1943_0_0t9
private theorem n1943_0_0j4 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1943_valid endpointValue1944_valid endpointPass1943_4
private theorem n1943_0_0j10 : SpanFeatureComponent (atomOwner ⟨1943,by decide⟩) 123 (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) (⟨435507931,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1943_valid endpointValue1944_valid endpointPass1943_10
theorem atomReplay1943 : Numerics.SpanFeatureBounds (atomOwner ⟨1943,by decide⟩) (atomSpan ⟨1943,by decide⟩) (atomLeft ⟨1943,by decide⟩) (atomRight ⟨1943,by decide⟩) := by
  have hs : atomSpan ⟨1943,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1943,by decide⟩ = (⟨27872281493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1943,by decide⟩ = (⟨435507931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1943_0_0j0
  · exact n1943_0_0j1
  · exact n1943_0_0j2
  · exact n1943_0_0j3
  · exact n1943_0_0j4
  · exact n1943_0_0j5
  · exact n1943_0_0j6
  · exact n1943_0_0j7
  · exact n1943_0_0j8
  · exact n1943_0_0j9
  · exact n1943_0_0j10
private theorem n1944_0_0j0 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t0
private theorem n1944_0_0j1 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t1
private theorem n1944_0_0j2 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t2
private theorem n1944_0_0j3 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t3
private theorem n1944_0_0j5 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t5
private theorem n1944_0_0j6 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1944_0_0v (fun _ => activeSpan123) n1944_0_0t6
private theorem n1944_0_0j7 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t7
private theorem n1944_0_0j8 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t8
private theorem n1944_0_0j9 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1944_0_0v (by simp) n1944_0_0t9
private theorem n1944_0_0j4 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1944_valid endpointValue1945_valid endpointPass1944_4
private theorem n1944_0_0j10 : SpanFeatureComponent (atomOwner ⟨1944,by decide⟩) 123 (⟨435507931,707788800,by decide,by decide⟩ : ℚ) (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1944_valid endpointValue1945_valid endpointPass1944_10
theorem atomReplay1944 : Numerics.SpanFeatureBounds (atomOwner ⟨1944,by decide⟩) (atomSpan ⟨1944,by decide⟩) (atomLeft ⟨1944,by decide⟩) (atomRight ⟨1944,by decide⟩) := by
  have hs : atomSpan ⟨1944,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1944,by decide⟩ = (⟨435507931,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1944,by decide⟩ = (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1944_0_0j0
  · exact n1944_0_0j1
  · exact n1944_0_0j2
  · exact n1944_0_0j3
  · exact n1944_0_0j4
  · exact n1944_0_0j5
  · exact n1944_0_0j6
  · exact n1944_0_0j7
  · exact n1944_0_0j8
  · exact n1944_0_0j9
  · exact n1944_0_0j10
private theorem n1945_0_0j0 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t0
private theorem n1945_0_0j1 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t1
private theorem n1945_0_0j2 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t2
private theorem n1945_0_0j3 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t3
private theorem n1945_0_0j5 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t5
private theorem n1945_0_0j6 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1945_0_0v (fun _ => activeSpan123) n1945_0_0t6
private theorem n1945_0_0j7 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t7
private theorem n1945_0_0j8 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t8
private theorem n1945_0_0j9 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1945_0_0v (by simp) n1945_0_0t9
private theorem n1945_0_0j4 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1945_valid endpointValue1946_valid endpointPass1945_4
private theorem n1945_0_0j10 : SpanFeatureComponent (atomOwner ⟨1945,by decide⟩) 123 (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1945_valid endpointValue1946_valid endpointPass1945_10
theorem atomReplay1945 : Numerics.SpanFeatureBounds (atomOwner ⟨1945,by decide⟩) (atomSpan ⟨1945,by decide⟩) (atomLeft ⟨1945,by decide⟩) (atomRight ⟨1945,by decide⟩) := by
  have hs : atomSpan ⟨1945,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1945,by decide⟩ = (⟨1032323529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1945,by decide⟩ = (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1945_0_0j0
  · exact n1945_0_0j1
  · exact n1945_0_0j2
  · exact n1945_0_0j3
  · exact n1945_0_0j4
  · exact n1945_0_0j5
  · exact n1945_0_0j6
  · exact n1945_0_0j7
  · exact n1945_0_0j8
  · exact n1945_0_0j9
  · exact n1945_0_0j10
private theorem n1946_0_0j0 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t0
private theorem n1946_0_0j1 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t1
private theorem n1946_0_0j2 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t2
private theorem n1946_0_0j3 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t3
private theorem n1946_0_0j5 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t5
private theorem n1946_0_0j6 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1946_0_0v (fun _ => activeSpan123) n1946_0_0t6
private theorem n1946_0_0j7 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t7
private theorem n1946_0_0j8 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t8
private theorem n1946_0_0j9 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1946_0_0v (by simp) n1946_0_0t9
private theorem n1946_0_0j4 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1946_valid endpointValue1947_valid endpointPass1946_4
private theorem n1946_0_0j10 : SpanFeatureComponent (atomOwner ⟨1946,by decide⟩) 123 (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1946_valid endpointValue1947_valid endpointPass1946_10
theorem atomReplay1946 : Numerics.SpanFeatureBounds (atomOwner ⟨1946,by decide⟩) (atomSpan ⟨1946,by decide⟩) (atomLeft ⟨1946,by decide⟩) (atomRight ⟨1946,by decide⟩) := by
  have hs : atomSpan ⟨1946,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1946,by decide⟩ = (⟨3484120573,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1946,by decide⟩ = (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1946_0_0j0
  · exact n1946_0_0j1
  · exact n1946_0_0j2
  · exact n1946_0_0j3
  · exact n1946_0_0j4
  · exact n1946_0_0j5
  · exact n1946_0_0j6
  · exact n1946_0_0j7
  · exact n1946_0_0j8
  · exact n1946_0_0j9
  · exact n1946_0_0j10
private theorem n1947_0_0j0 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t0
private theorem n1947_0_0j1 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t1
private theorem n1947_0_0j2 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t2
private theorem n1947_0_0j3 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t3
private theorem n1947_0_0j5 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t5
private theorem n1947_0_0j6 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1947_0_0v (fun _ => activeSpan123) n1947_0_0t6
private theorem n1947_0_0j7 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t7
private theorem n1947_0_0j8 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t8
private theorem n1947_0_0j9 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1947_0_0v (by simp) n1947_0_0t9
private theorem n1947_0_0j4 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1947_valid endpointValue1948_valid endpointPass1947_4
private theorem n1947_0_0j10 : SpanFeatureComponent (atomOwner ⟨1947,by decide⟩) 123 (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) (⟨2016307,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1947_valid endpointValue1948_valid endpointPass1947_10
theorem atomReplay1947 : Numerics.SpanFeatureBounds (atomOwner ⟨1947,by decide⟩) (atomSpan ⟨1947,by decide⟩) (atomLeft ⟨1947,by decide⟩) (atomRight ⟨1947,by decide⟩) := by
  have hs : atomSpan ⟨1947,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1947,by decide⟩ = (⟨27873195481,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1947,by decide⟩ = (⟨2016307,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1947_0_0j0
  · exact n1947_0_0j1
  · exact n1947_0_0j2
  · exact n1947_0_0j3
  · exact n1947_0_0j4
  · exact n1947_0_0j5
  · exact n1947_0_0j6
  · exact n1947_0_0j7
  · exact n1947_0_0j8
  · exact n1947_0_0j9
  · exact n1947_0_0j10
private theorem n1948_0_0j0 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t0
private theorem n1948_0_0j1 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t1
private theorem n1948_0_0j2 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t2
private theorem n1948_0_0j3 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t3
private theorem n1948_0_0j5 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t5
private theorem n1948_0_0j6 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1948_0_0v (fun _ => activeSpan123) n1948_0_0t6
private theorem n1948_0_0j7 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t7
private theorem n1948_0_0j8 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t8
private theorem n1948_0_0j9 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1948_0_0v (by simp) n1948_0_0t9
private theorem n1948_0_0j4 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1948_valid endpointValue1949_valid endpointPass1948_4
private theorem n1948_0_0j10 : SpanFeatureComponent (atomOwner ⟨1948,by decide⟩) 123 (⟨2016307,3276800,by decide,by decide⟩ : ℚ) (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1948_valid endpointValue1949_valid endpointPass1948_10
theorem atomReplay1948 : Numerics.SpanFeatureBounds (atomOwner ⟨1948,by decide⟩) (atomSpan ⟨1948,by decide⟩) (atomLeft ⟨1948,by decide⟩) (atomRight ⟨1948,by decide⟩) := by
  have hs : atomSpan ⟨1948,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1948,by decide⟩ = (⟨2016307,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1948,by decide⟩ = (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1948_0_0j0
  · exact n1948_0_0j1
  · exact n1948_0_0j2
  · exact n1948_0_0j3
  · exact n1948_0_0j4
  · exact n1948_0_0j5
  · exact n1948_0_0j6
  · exact n1948_0_0j7
  · exact n1948_0_0j8
  · exact n1948_0_0j9
  · exact n1948_0_0j10
private theorem n1949_0_0j0 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t0
private theorem n1949_0_0j1 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t1
private theorem n1949_0_0j2 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t2
private theorem n1949_0_0j3 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t3
private theorem n1949_0_0j5 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t5
private theorem n1949_0_0j6 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1949_0_0v (fun _ => activeSpan123) n1949_0_0t6
private theorem n1949_0_0j7 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t7
private theorem n1949_0_0j8 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t8
private theorem n1949_0_0j9 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1949_0_0v (by simp) n1949_0_0t9
private theorem n1949_0_0j4 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1949_valid endpointValue1950_valid endpointPass1949_4
private theorem n1949_0_0j10 : SpanFeatureComponent (atomOwner ⟨1949,by decide⟩) 123 (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1949_valid endpointValue1950_valid endpointPass1949_10
theorem atomReplay1949 : Numerics.SpanFeatureBounds (atomOwner ⟨1949,by decide⟩) (atomSpan ⟨1949,by decide⟩) (atomLeft ⟨1949,by decide⟩) (atomRight ⟨1949,by decide⟩) := by
  have hs : atomSpan ⟨1949,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1949,by decide⟩ = (⟨27873662039,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1949,by decide⟩ = (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1949_0_0j0
  · exact n1949_0_0j1
  · exact n1949_0_0j2
  · exact n1949_0_0j3
  · exact n1949_0_0j4
  · exact n1949_0_0j5
  · exact n1949_0_0j6
  · exact n1949_0_0j7
  · exact n1949_0_0j8
  · exact n1949_0_0j9
  · exact n1949_0_0j10
private theorem n1950_0_0j0 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t0
private theorem n1950_0_0j1 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t1
private theorem n1950_0_0j2 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t2
private theorem n1950_0_0j3 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t3
private theorem n1950_0_0j5 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t5
private theorem n1950_0_0j6 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1950_0_0v (fun _ => activeSpan123) n1950_0_0t6
private theorem n1950_0_0j7 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t7
private theorem n1950_0_0j8 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t8
private theorem n1950_0_0j9 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1950_0_0v (by simp) n1950_0_0t9
private theorem n1950_0_0j4 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1950_valid endpointValue1951_valid endpointPass1950_4
private theorem n1950_0_0j10 : SpanFeatureComponent (atomOwner ⟨1950,by decide⟩) 123 (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1950_valid endpointValue1951_valid endpointPass1950_10
theorem atomReplay1950 : Numerics.SpanFeatureBounds (atomOwner ⟨1950,by decide⟩) (atomSpan ⟨1950,by decide⟩) (atomLeft ⟨1950,by decide⟩) (atomRight ⟨1950,by decide⟩) := by
  have hs : atomSpan ⟨1950,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1950,by decide⟩ = (⟨3484237211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1950,by decide⟩ = (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1950_0_0j0
  · exact n1950_0_0j1
  · exact n1950_0_0j2
  · exact n1950_0_0j3
  · exact n1950_0_0j4
  · exact n1950_0_0j5
  · exact n1950_0_0j6
  · exact n1950_0_0j7
  · exact n1950_0_0j8
  · exact n1950_0_0j9
  · exact n1950_0_0j10
private theorem n1951_0_0j0 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t0
private theorem n1951_0_0j1 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t1
private theorem n1951_0_0j2 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t2
private theorem n1951_0_0j3 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t3
private theorem n1951_0_0j5 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t5
private theorem n1951_0_0j6 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n1951_0_0v (fun _ => activeSpan123) n1951_0_0t6
private theorem n1951_0_0j7 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t7
private theorem n1951_0_0j8 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t8
private theorem n1951_0_0j9 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1951_0_0v (by simp) n1951_0_0t9
private theorem n1951_0_0j4 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1951_valid endpointValue1952_valid endpointPass1951_4
private theorem n1951_0_0j10 : SpanFeatureComponent (atomOwner ⟨1951,by decide⟩) 123 (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) (⟨435537089,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1951_valid endpointValue1952_valid endpointPass1951_10
theorem atomReplay1951 : Numerics.SpanFeatureBounds (atomOwner ⟨1951,by decide⟩) (atomSpan ⟨1951,by decide⟩) (atomLeft ⟨1951,by decide⟩) (atomRight ⟨1951,by decide⟩) := by
  have hs : atomSpan ⟨1951,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨1951,by decide⟩ = (⟨1032375367,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1951,by decide⟩ = (⟨435537089,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1951_0_0j0
  · exact n1951_0_0j1
  · exact n1951_0_0j2
  · exact n1951_0_0j3
  · exact n1951_0_0j4
  · exact n1951_0_0j5
  · exact n1951_0_0j6
  · exact n1951_0_0j7
  · exact n1951_0_0j8
  · exact n1951_0_0j9
  · exact n1951_0_0j10

theorem replayPart60 : CoversIndices AtomReplayed 1920 1952 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1920 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1920
  · intro h
    exact atomReplay1921
  · intro h
    exact atomReplay1922
  · intro h
    exact atomReplay1923
  · intro h
    exact atomReplay1924
  · intro h
    exact atomReplay1925
  · intro h
    exact atomReplay1926
  · intro h
    exact atomReplay1927
  · intro h
    exact atomReplay1928
  · intro h
    exact atomReplay1929
  · intro h
    exact atomReplay1930
  · intro h
    exact atomReplay1931
  · intro h
    exact atomReplay1932
  · intro h
    exact atomReplay1933
  · intro h
    exact atomReplay1934
  · intro h
    exact atomReplay1935
  · intro h
    exact atomReplay1936
  · intro h
    exact atomReplay1937
  · intro h
    exact atomReplay1938
  · intro h
    exact atomReplay1939
  · intro h
    exact atomReplay1940
  · intro h
    exact atomReplay1941
  · intro h
    exact atomReplay1942
  · intro h
    exact atomReplay1943
  · intro h
    exact atomReplay1944
  · intro h
    exact atomReplay1945
  · intro h
    exact atomReplay1946
  · intro h
    exact atomReplay1947
  · intro h
    exact atomReplay1948
  · intro h
    exact atomReplay1949
  · intro h
    exact atomReplay1950
  · intro h
    exact atomReplay1951
end Frankl.CertificateFeature
