import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part051
import Frankl.CertificateFeatureReplay.Part049
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1632_0_0j0 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t0
private theorem n1632_0_0j1 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t1
private theorem n1632_0_0j2 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t2
private theorem n1632_0_0j3 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t3
private theorem n1632_0_0j5 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t5
private theorem n1632_0_0j6 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1632_0_0v (fun _ => activeSpan122) n1632_0_0t6
private theorem n1632_0_0j7 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t7
private theorem n1632_0_0j8 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t8
private theorem n1632_0_0j9 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1632_0_0v (by simp) n1632_0_0t9
private theorem n1632_0_0j4 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1632_valid endpointValue1633_valid endpointPass1632_4
private theorem n1632_0_0j10 : SpanFeatureComponent (atomOwner ⟨1632,by decide⟩) 122 (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1632_valid endpointValue1633_valid endpointPass1632_10
theorem atomReplay1632 : Numerics.SpanFeatureBounds (atomOwner ⟨1632,by decide⟩) (atomSpan ⟨1632,by decide⟩) (atomLeft ⟨1632,by decide⟩) (atomRight ⟨1632,by decide⟩) := by
  have hs : atomSpan ⟨1632,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1632,by decide⟩ = (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1632,by decide⟩ = (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1632_0_0j0
  · exact n1632_0_0j1
  · exact n1632_0_0j2
  · exact n1632_0_0j3
  · exact n1632_0_0j4
  · exact n1632_0_0j5
  · exact n1632_0_0j6
  · exact n1632_0_0j7
  · exact n1632_0_0j8
  · exact n1632_0_0j9
  · exact n1632_0_0j10
private theorem n1633_0_0j0 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t0
private theorem n1633_0_0j1 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t1
private theorem n1633_0_0j2 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t2
private theorem n1633_0_0j3 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t3
private theorem n1633_0_0j5 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t5
private theorem n1633_0_0j6 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1633_0_0v (fun _ => activeSpan122) n1633_0_0t6
private theorem n1633_0_0j7 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t7
private theorem n1633_0_0j8 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t8
private theorem n1633_0_0j9 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1633_0_0v (by simp) n1633_0_0t9
private theorem n1633_0_0j4 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1633_valid endpointValue1634_valid endpointPass1633_4
private theorem n1633_0_0j10 : SpanFeatureComponent (atomOwner ⟨1633,by decide⟩) 122 (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) (⟨16083239,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1633_valid endpointValue1634_valid endpointPass1633_10
theorem atomReplay1633 : Numerics.SpanFeatureBounds (atomOwner ⟨1633,by decide⟩) (atomSpan ⟨1633,by decide⟩) (atomLeft ⟨1633,by decide⟩) (atomRight ⟨1633,by decide⟩) := by
  have hs : atomSpan ⟨1633,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1633,by decide⟩ = (⟨27791429293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1633,by decide⟩ = (⟨16083239,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1633_0_0j0
  · exact n1633_0_0j1
  · exact n1633_0_0j2
  · exact n1633_0_0j3
  · exact n1633_0_0j4
  · exact n1633_0_0j5
  · exact n1633_0_0j6
  · exact n1633_0_0j7
  · exact n1633_0_0j8
  · exact n1633_0_0j9
  · exact n1633_0_0j10
private theorem n1634_0_0j0 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t0
private theorem n1634_0_0j1 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t1
private theorem n1634_0_0j2 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t2
private theorem n1634_0_0j3 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t3
private theorem n1634_0_0j5 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t5
private theorem n1634_0_0j6 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1634_0_0v (fun _ => activeSpan122) n1634_0_0t6
private theorem n1634_0_0j7 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t7
private theorem n1634_0_0j8 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t8
private theorem n1634_0_0j9 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1634_0_0v (by simp) n1634_0_0t9
private theorem n1634_0_0j4 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1634_valid endpointValue1635_valid endpointPass1634_4
private theorem n1634_0_0j10 : SpanFeatureComponent (atomOwner ⟨1634,by decide⟩) 122 (⟨16083239,26214400,by decide,by decide⟩ : ℚ) (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1634_valid endpointValue1635_valid endpointPass1634_10
theorem atomReplay1634 : Numerics.SpanFeatureBounds (atomOwner ⟨1634,by decide⟩) (atomSpan ⟨1634,by decide⟩) (atomLeft ⟨1634,by decide⟩) (atomRight ⟨1634,by decide⟩) := by
  have hs : atomSpan ⟨1634,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1634,by decide⟩ = (⟨16083239,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1634,by decide⟩ = (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1634_0_0j0
  · exact n1634_0_0j1
  · exact n1634_0_0j2
  · exact n1634_0_0j3
  · exact n1634_0_0j4
  · exact n1634_0_0j5
  · exact n1634_0_0j6
  · exact n1634_0_0j7
  · exact n1634_0_0j8
  · exact n1634_0_0j9
  · exact n1634_0_0j10
private theorem n1635_0_0j0 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t0
private theorem n1635_0_0j1 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t1
private theorem n1635_0_0j2 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t2
private theorem n1635_0_0j3 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t3
private theorem n1635_0_0j5 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t5
private theorem n1635_0_0j6 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1635_0_0v (fun _ => activeSpan122) n1635_0_0t6
private theorem n1635_0_0j7 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t7
private theorem n1635_0_0j8 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t8
private theorem n1635_0_0j9 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1635_0_0v (by simp) n1635_0_0t9
private theorem n1635_0_0j4 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1635_valid endpointValue1636_valid endpointPass1635_4
private theorem n1635_0_0j10 : SpanFeatureComponent (atomOwner ⟨1635,by decide⟩) 122 (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1635_valid endpointValue1636_valid endpointPass1635_10
theorem atomReplay1635 : Numerics.SpanFeatureBounds (atomOwner ⟨1635,by decide⟩) (atomSpan ⟨1635,by decide⟩) (atomLeft ⟨1635,by decide⟩) (atomRight ⟨1635,by decide⟩) := by
  have hs : atomSpan ⟨1635,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1635,by decide⟩ = (⟨27792244043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1635,by decide⟩ = (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1635_0_0j0
  · exact n1635_0_0j1
  · exact n1635_0_0j2
  · exact n1635_0_0j3
  · exact n1635_0_0j4
  · exact n1635_0_0j5
  · exact n1635_0_0j6
  · exact n1635_0_0j7
  · exact n1635_0_0j8
  · exact n1635_0_0j9
  · exact n1635_0_0j10
private theorem n1636_0_0j0 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t0
private theorem n1636_0_0j1 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t1
private theorem n1636_0_0j2 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t2
private theorem n1636_0_0j3 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t3
private theorem n1636_0_0j5 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t5
private theorem n1636_0_0j6 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1636_0_0v (fun _ => activeSpan122) n1636_0_0t6
private theorem n1636_0_0j7 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t7
private theorem n1636_0_0j8 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t8
private theorem n1636_0_0j9 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1636_0_0v (by simp) n1636_0_0t9
private theorem n1636_0_0j4 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1636_valid endpointValue1637_valid endpointPass1636_4
private theorem n1636_0_0j10 : SpanFeatureComponent (atomOwner ⟨1636,by decide⟩) 122 (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1636_valid endpointValue1637_valid endpointPass1636_10
theorem atomReplay1636 : Numerics.SpanFeatureBounds (atomOwner ⟨1636,by decide⟩) (atomSpan ⟨1636,by decide⟩) (atomLeft ⟨1636,by decide⟩) (atomRight ⟨1636,by decide⟩) := by
  have hs : atomSpan ⟨1636,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1636,by decide⟩ = (⟨694816261,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1636,by decide⟩ = (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1636_0_0j0
  · exact n1636_0_0j1
  · exact n1636_0_0j2
  · exact n1636_0_0j3
  · exact n1636_0_0j4
  · exact n1636_0_0j5
  · exact n1636_0_0j6
  · exact n1636_0_0j7
  · exact n1636_0_0j8
  · exact n1636_0_0j9
  · exact n1636_0_0j10
private theorem n1637_0_0j0 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t0
private theorem n1637_0_0j1 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t1
private theorem n1637_0_0j2 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t2
private theorem n1637_0_0j3 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t3
private theorem n1637_0_0j5 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t5
private theorem n1637_0_0j6 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1637_0_0v (fun _ => activeSpan122) n1637_0_0t6
private theorem n1637_0_0j7 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t7
private theorem n1637_0_0j8 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t8
private theorem n1637_0_0j9 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1637_0_0v (by simp) n1637_0_0t9
private theorem n1637_0_0j4 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1637_valid endpointValue1638_valid endpointPass1637_4
private theorem n1637_0_0j10 : SpanFeatureComponent (atomOwner ⟨1637,by decide⟩) 122 (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) (⟨6785513,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1637_valid endpointValue1638_valid endpointPass1637_10
theorem atomReplay1637 : Numerics.SpanFeatureBounds (atomOwner ⟨1637,by decide⟩) (atomSpan ⟨1637,by decide⟩) (atomLeft ⟨1637,by decide⟩) (atomRight ⟨1637,by decide⟩) := by
  have hs : atomSpan ⟨1637,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1637,by decide⟩ = (⟨1029372451,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1637,by decide⟩ = (⟨6785513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1637_0_0j0
  · exact n1637_0_0j1
  · exact n1637_0_0j2
  · exact n1637_0_0j3
  · exact n1637_0_0j4
  · exact n1637_0_0j5
  · exact n1637_0_0j6
  · exact n1637_0_0j7
  · exact n1637_0_0j8
  · exact n1637_0_0j9
  · exact n1637_0_0j10
private theorem n1638_0_0j0 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t0
private theorem n1638_0_0j1 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t1
private theorem n1638_0_0j2 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t2
private theorem n1638_0_0j3 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t3
private theorem n1638_0_0j5 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t5
private theorem n1638_0_0j6 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1638_0_0v (fun _ => activeSpan122) n1638_0_0t6
private theorem n1638_0_0j7 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t7
private theorem n1638_0_0j8 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t8
private theorem n1638_0_0j9 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1638_0_0v (by simp) n1638_0_0t9
private theorem n1638_0_0j4 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1638_valid endpointValue1639_valid endpointPass1638_4
private theorem n1638_0_0j10 : SpanFeatureComponent (atomOwner ⟨1638,by decide⟩) 122 (⟨6785513,11059200,by decide,by decide⟩ : ℚ) (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1638_valid endpointValue1639_valid endpointPass1638_10
theorem atomReplay1638 : Numerics.SpanFeatureBounds (atomOwner ⟨1638,by decide⟩) (atomSpan ⟨1638,by decide⟩) (atomLeft ⟨1638,by decide⟩) (atomRight ⟨1638,by decide⟩) := by
  have hs : atomSpan ⟨1638,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1638,by decide⟩ = (⟨6785513,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1638,by decide⟩ = (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1638_0_0j0
  · exact n1638_0_0j1
  · exact n1638_0_0j2
  · exact n1638_0_0j3
  · exact n1638_0_0j4
  · exact n1638_0_0j5
  · exact n1638_0_0j6
  · exact n1638_0_0j7
  · exact n1638_0_0j8
  · exact n1638_0_0j9
  · exact n1638_0_0j10
private theorem n1639_0_0j0 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t0
private theorem n1639_0_0j1 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t1
private theorem n1639_0_0j2 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t2
private theorem n1639_0_0j3 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t3
private theorem n1639_0_0j5 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t5
private theorem n1639_0_0j6 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1639_0_0v (fun _ => activeSpan122) n1639_0_0t6
private theorem n1639_0_0j7 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t7
private theorem n1639_0_0j8 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t8
private theorem n1639_0_0j9 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1639_0_0v (by simp) n1639_0_0t9
private theorem n1639_0_0j4 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1639_valid endpointValue1640_valid endpointPass1639_4
private theorem n1639_0_0j10 : SpanFeatureComponent (atomOwner ⟨1639,by decide⟩) 122 (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) (⟨128677173,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1639_valid endpointValue1640_valid endpointPass1639_10
theorem atomReplay1639 : Numerics.SpanFeatureBounds (atomOwner ⟨1639,by decide⟩) (atomSpan ⟨1639,by decide⟩) (atomLeft ⟨1639,by decide⟩) (atomRight ⟨1639,by decide⟩) := by
  have hs : atomSpan ⟨1639,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1639,by decide⟩ = (⟨27793865647,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1639,by decide⟩ = (⟨128677173,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1639_0_0j0
  · exact n1639_0_0j1
  · exact n1639_0_0j2
  · exact n1639_0_0j3
  · exact n1639_0_0j4
  · exact n1639_0_0j5
  · exact n1639_0_0j6
  · exact n1639_0_0j7
  · exact n1639_0_0j8
  · exact n1639_0_0j9
  · exact n1639_0_0j10
private theorem n1640_0_0j0 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t0
private theorem n1640_0_0j1 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t1
private theorem n1640_0_0j2 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t2
private theorem n1640_0_0j3 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t3
private theorem n1640_0_0j5 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t5
private theorem n1640_0_0j6 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1640_0_0v (fun _ => activeSpan122) n1640_0_0t6
private theorem n1640_0_0j7 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t7
private theorem n1640_0_0j8 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t8
private theorem n1640_0_0j9 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1640_0_0v (by simp) n1640_0_0t9
private theorem n1640_0_0j4 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1640_valid endpointValue1641_valid endpointPass1640_4
private theorem n1640_0_0j10 : SpanFeatureComponent (atomOwner ⟨1640,by decide⟩) 122 (⟨128677173,209715200,by decide,by decide⟩ : ℚ) (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1640_valid endpointValue1641_valid endpointPass1640_10
theorem atomReplay1640 : Numerics.SpanFeatureBounds (atomOwner ⟨1640,by decide⟩) (atomSpan ⟨1640,by decide⟩) (atomLeft ⟨1640,by decide⟩) (atomRight ⟨1640,by decide⟩) := by
  have hs : atomSpan ⟨1640,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1640,by decide⟩ = (⟨128677173,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1640,by decide⟩ = (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1640_0_0j0
  · exact n1640_0_0j1
  · exact n1640_0_0j2
  · exact n1640_0_0j3
  · exact n1640_0_0j4
  · exact n1640_0_0j5
  · exact n1640_0_0j6
  · exact n1640_0_0j7
  · exact n1640_0_0j8
  · exact n1640_0_0j9
  · exact n1640_0_0j10
private theorem n1641_0_0j0 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t0
private theorem n1641_0_0j1 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t1
private theorem n1641_0_0j2 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t2
private theorem n1641_0_0j3 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t3
private theorem n1641_0_0j5 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t5
private theorem n1641_0_0j6 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1641_0_0v (fun _ => activeSpan122) n1641_0_0t6
private theorem n1641_0_0j7 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t7
private theorem n1641_0_0j8 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t8
private theorem n1641_0_0j9 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1641_0_0v (by simp) n1641_0_0t9
private theorem n1641_0_0j4 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1641_valid endpointValue1642_valid endpointPass1641_4
private theorem n1641_0_0j10 : SpanFeatureComponent (atomOwner ⟨1641,by decide⟩) 122 (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) (⟨434298043,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1641_valid endpointValue1642_valid endpointPass1641_10
theorem atomReplay1641 : Numerics.SpanFeatureBounds (atomOwner ⟨1641,by decide⟩) (atomSpan ⟨1641,by decide⟩) (atomLeft ⟨1641,by decide⟩) (atomRight ⟨1641,by decide⟩) := by
  have hs : atomSpan ⟨1641,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1641,by decide⟩ = (⟨5558934481,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1641,by decide⟩ = (⟨434298043,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1641_0_0j0
  · exact n1641_0_0j1
  · exact n1641_0_0j2
  · exact n1641_0_0j3
  · exact n1641_0_0j4
  · exact n1641_0_0j5
  · exact n1641_0_0j6
  · exact n1641_0_0j7
  · exact n1641_0_0j8
  · exact n1641_0_0j9
  · exact n1641_0_0j10
private theorem n1642_0_0j0 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t0
private theorem n1642_0_0j1 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t1
private theorem n1642_0_0j2 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t2
private theorem n1642_0_0j3 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t3
private theorem n1642_0_0j5 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t5
private theorem n1642_0_0j6 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1642_0_0v (fun _ => activeSpan122) n1642_0_0t6
private theorem n1642_0_0j7 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t7
private theorem n1642_0_0j8 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t8
private theorem n1642_0_0j9 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1642_0_0v (by simp) n1642_0_0t9
private theorem n1642_0_0j4 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1642_valid endpointValue1643_valid endpointPass1642_4
private theorem n1642_0_0j10 : SpanFeatureComponent (atomOwner ⟨1642,by decide⟩) 122 (⟨434298043,707788800,by decide,by decide⟩ : ℚ) (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1642_valid endpointValue1643_valid endpointPass1642_10
theorem atomReplay1642 : Numerics.SpanFeatureBounds (atomOwner ⟨1642,by decide⟩) (atomSpan ⟨1642,by decide⟩) (atomLeft ⟨1642,by decide⟩) (atomRight ⟨1642,by decide⟩) := by
  have hs : atomSpan ⟨1642,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1642,by decide⟩ = (⟨434298043,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1642,by decide⟩ = (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1642_0_0j0
  · exact n1642_0_0j1
  · exact n1642_0_0j2
  · exact n1642_0_0j3
  · exact n1642_0_0j4
  · exact n1642_0_0j5
  · exact n1642_0_0j6
  · exact n1642_0_0j7
  · exact n1642_0_0j8
  · exact n1642_0_0j9
  · exact n1642_0_0j10
private theorem n1643_0_0j0 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t0
private theorem n1643_0_0j1 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t1
private theorem n1643_0_0j2 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t2
private theorem n1643_0_0j3 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t3
private theorem n1643_0_0j5 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t5
private theorem n1643_0_0j6 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1643_0_0v (fun _ => activeSpan122) n1643_0_0t6
private theorem n1643_0_0j7 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t7
private theorem n1643_0_0j8 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t8
private theorem n1643_0_0j9 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1643_0_0v (by simp) n1643_0_0t9
private theorem n1643_0_0j4 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1643_valid endpointValue1644_valid endpointPass1643_4
private theorem n1643_0_0j10 : SpanFeatureComponent (atomOwner ⟨1643,by decide⟩) 122 (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1643_valid endpointValue1644_valid endpointPass1643_10
theorem atomReplay1643 : Numerics.SpanFeatureBounds (atomOwner ⟨1643,by decide⟩) (atomSpan ⟨1643,by decide⟩) (atomLeft ⟨1643,by decide⟩) (atomRight ⟨1643,by decide⟩) := by
  have hs : atomSpan ⟨1643,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1643,by decide⟩ = (⟨1029462089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1643,by decide⟩ = (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1643_0_0j0
  · exact n1643_0_0j1
  · exact n1643_0_0j2
  · exact n1643_0_0j3
  · exact n1643_0_0j4
  · exact n1643_0_0j5
  · exact n1643_0_0j6
  · exact n1643_0_0j7
  · exact n1643_0_0j8
  · exact n1643_0_0j9
  · exact n1643_0_0j10
private theorem n1644_0_0j0 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t0
private theorem n1644_0_0j1 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t1
private theorem n1644_0_0j2 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t2
private theorem n1644_0_0j3 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t3
private theorem n1644_0_0j5 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t5
private theorem n1644_0_0j6 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1644_0_0v (fun _ => activeSpan122) n1644_0_0t6
private theorem n1644_0_0j7 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t7
private theorem n1644_0_0j8 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t8
private theorem n1644_0_0j9 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1644_0_0v (by simp) n1644_0_0t9
private theorem n1644_0_0j4 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1644_valid endpointValue1645_valid endpointPass1644_4
private theorem n1644_0_0j10 : SpanFeatureComponent (atomOwner ⟨1644,by decide⟩) 122 (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1644_valid endpointValue1645_valid endpointPass1644_10
theorem atomReplay1644 : Numerics.SpanFeatureBounds (atomOwner ⟨1644,by decide⟩) (atomSpan ⟨1644,by decide⟩) (atomLeft ⟨1644,by decide⟩) (atomRight ⟨1644,by decide⟩) := by
  have hs : atomSpan ⟨1644,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1644,by decide⟩ = (⟨3474484669,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1644,by decide⟩ = (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1644_0_0j0
  · exact n1644_0_0j1
  · exact n1644_0_0j2
  · exact n1644_0_0j3
  · exact n1644_0_0j4
  · exact n1644_0_0j5
  · exact n1644_0_0j6
  · exact n1644_0_0j7
  · exact n1644_0_0j8
  · exact n1644_0_0j9
  · exact n1644_0_0j10
private theorem n1645_0_0j0 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t0
private theorem n1645_0_0j1 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t1
private theorem n1645_0_0j2 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t2
private theorem n1645_0_0j3 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t3
private theorem n1645_0_0j5 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t5
private theorem n1645_0_0j6 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1645_0_0v (fun _ => activeSpan122) n1645_0_0t6
private theorem n1645_0_0j7 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t7
private theorem n1645_0_0j8 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t8
private theorem n1645_0_0j9 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1645_0_0v (by simp) n1645_0_0t9
private theorem n1645_0_0j4 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1645_valid endpointValue1646_valid endpointPass1645_4
private theorem n1645_0_0j10 : SpanFeatureComponent (atomOwner ⟨1645,by decide⟩) 122 (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) (⟨402151,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1645_valid endpointValue1646_valid endpointPass1645_10
theorem atomReplay1645 : Numerics.SpanFeatureBounds (atomOwner ⟨1645,by decide⟩) (atomSpan ⟨1645,by decide⟩) (atomLeft ⟨1645,by decide⟩) (atomRight ⟨1645,by decide⟩) := by
  have hs : atomSpan ⟨1645,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1645,by decide⟩ = (⟨27796277593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1645,by decide⟩ = (⟨402151,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1645_0_0j0
  · exact n1645_0_0j1
  · exact n1645_0_0j2
  · exact n1645_0_0j3
  · exact n1645_0_0j4
  · exact n1645_0_0j5
  · exact n1645_0_0j6
  · exact n1645_0_0j7
  · exact n1645_0_0j8
  · exact n1645_0_0j9
  · exact n1645_0_0j10
private theorem n1646_0_0j0 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t0
private theorem n1646_0_0j1 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t1
private theorem n1646_0_0j2 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t2
private theorem n1646_0_0j3 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t3
private theorem n1646_0_0j5 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t5
private theorem n1646_0_0j6 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1646_0_0v (fun _ => activeSpan122) n1646_0_0t6
private theorem n1646_0_0j7 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t7
private theorem n1646_0_0j8 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t8
private theorem n1646_0_0j9 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1646_0_0v (by simp) n1646_0_0t9
private theorem n1646_0_0j4 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1646_valid endpointValue1647_valid endpointPass1646_4
private theorem n1646_0_0j10 : SpanFeatureComponent (atomOwner ⟨1646,by decide⟩) 122 (⟨402151,655360,by decide,by decide⟩ : ℚ) (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1646_valid endpointValue1647_valid endpointPass1646_10
theorem atomReplay1646 : Numerics.SpanFeatureBounds (atomOwner ⟨1646,by decide⟩) (atomSpan ⟨1646,by decide⟩) (atomLeft ⟨1646,by decide⟩) (atomRight ⟨1646,by decide⟩) := by
  have hs : atomSpan ⟨1646,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1646,by decide⟩ = (⟨402151,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1646,by decide⟩ = (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1646_0_0j0
  · exact n1646_0_0j1
  · exact n1646_0_0j2
  · exact n1646_0_0j3
  · exact n1646_0_0j4
  · exact n1646_0_0j5
  · exact n1646_0_0j6
  · exact n1646_0_0j7
  · exact n1646_0_0j8
  · exact n1646_0_0j9
  · exact n1646_0_0j10
private theorem n1647_0_0j0 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t0
private theorem n1647_0_0j1 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t1
private theorem n1647_0_0j2 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t2
private theorem n1647_0_0j3 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t3
private theorem n1647_0_0j5 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t5
private theorem n1647_0_0j6 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1647_0_0v (fun _ => activeSpan122) n1647_0_0t6
private theorem n1647_0_0j7 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t7
private theorem n1647_0_0j8 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t8
private theorem n1647_0_0j9 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1647_0_0v (by simp) n1647_0_0t9
private theorem n1647_0_0j4 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1647_valid endpointValue1648_valid endpointPass1647_4
private theorem n1647_0_0j10 : SpanFeatureComponent (atomOwner ⟨1647,by decide⟩) 122 (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1647_valid endpointValue1648_valid endpointPass1647_10
theorem atomReplay1647 : Numerics.SpanFeatureBounds (atomOwner ⟨1647,by decide⟩) (atomSpan ⟨1647,by decide⟩) (atomLeft ⟨1647,by decide⟩) (atomRight ⟨1647,by decide⟩) := by
  have hs : atomSpan ⟨1647,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1647,by decide⟩ = (⟨27797075927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1647,by decide⟩ = (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1647_0_0j0
  · exact n1647_0_0j1
  · exact n1647_0_0j2
  · exact n1647_0_0j3
  · exact n1647_0_0j4
  · exact n1647_0_0j5
  · exact n1647_0_0j6
  · exact n1647_0_0j7
  · exact n1647_0_0j8
  · exact n1647_0_0j9
  · exact n1647_0_0j10
private theorem n1648_0_0j0 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t0
private theorem n1648_0_0j1 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t1
private theorem n1648_0_0j2 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t2
private theorem n1648_0_0j3 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t3
private theorem n1648_0_0j5 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t5
private theorem n1648_0_0j6 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1648_0_0v (fun _ => activeSpan122) n1648_0_0t6
private theorem n1648_0_0j7 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t7
private theorem n1648_0_0j8 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t8
private theorem n1648_0_0j9 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1648_0_0v (by simp) n1648_0_0t9
private theorem n1648_0_0j4 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1648_valid endpointValue1649_valid endpointPass1648_4
private theorem n1648_0_0j10 : SpanFeatureComponent (atomOwner ⟨1648,by decide⟩) 122 (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1648_valid endpointValue1649_valid endpointPass1648_10
theorem atomReplay1648 : Numerics.SpanFeatureBounds (atomOwner ⟨1648,by decide⟩) (atomSpan ⟨1648,by decide⟩) (atomLeft ⟨1648,by decide⟩) (atomRight ⟨1648,by decide⟩) := by
  have hs : atomSpan ⟨1648,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1648,by decide⟩ = (⟨3474684251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1648,by decide⟩ = (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1648_0_0j0
  · exact n1648_0_0j1
  · exact n1648_0_0j2
  · exact n1648_0_0j3
  · exact n1648_0_0j4
  · exact n1648_0_0j5
  · exact n1648_0_0j6
  · exact n1648_0_0j7
  · exact n1648_0_0j8
  · exact n1648_0_0j9
  · exact n1648_0_0j10
private theorem n1649_0_0j0 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t0
private theorem n1649_0_0j1 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t1
private theorem n1649_0_0j2 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t2
private theorem n1649_0_0j3 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t3
private theorem n1649_0_0j5 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t5
private theorem n1649_0_0j6 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1649_0_0v (fun _ => activeSpan122) n1649_0_0t6
private theorem n1649_0_0j7 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t7
private theorem n1649_0_0j8 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t8
private theorem n1649_0_0j9 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1649_0_0v (by simp) n1649_0_0t9
private theorem n1649_0_0j4 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1649_valid endpointValue1650_valid endpointPass1649_4
private theorem n1649_0_0j10 : SpanFeatureComponent (atomOwner ⟨1649,by decide⟩) 122 (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) (⟨434347937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1649_valid endpointValue1650_valid endpointPass1649_10
theorem atomReplay1649 : Numerics.SpanFeatureBounds (atomOwner ⟨1649,by decide⟩) (atomSpan ⟨1649,by decide⟩) (atomLeft ⟨1649,by decide⟩) (atomRight ⟨1649,by decide⟩) := by
  have hs : atomSpan ⟨1649,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1649,by decide⟩ = (⟨1029550791,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1649,by decide⟩ = (⟨434347937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1649_0_0j0
  · exact n1649_0_0j1
  · exact n1649_0_0j2
  · exact n1649_0_0j3
  · exact n1649_0_0j4
  · exact n1649_0_0j5
  · exact n1649_0_0j6
  · exact n1649_0_0j7
  · exact n1649_0_0j8
  · exact n1649_0_0j9
  · exact n1649_0_0j10
private theorem n1650_0_0j0 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t0
private theorem n1650_0_0j1 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t1
private theorem n1650_0_0j2 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t2
private theorem n1650_0_0j3 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t3
private theorem n1650_0_0j5 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t5
private theorem n1650_0_0j6 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1650_0_0v (fun _ => activeSpan122) n1650_0_0t6
private theorem n1650_0_0j7 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t7
private theorem n1650_0_0j8 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t8
private theorem n1650_0_0j9 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1650_0_0v (by simp) n1650_0_0t9
private theorem n1650_0_0j4 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1650_valid endpointValue1651_valid endpointPass1650_4
private theorem n1650_0_0j10 : SpanFeatureComponent (atomOwner ⟨1650,by decide⟩) 122 (⟨434347937,707788800,by decide,by decide⟩ : ℚ) (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1650_valid endpointValue1651_valid endpointPass1650_10
theorem atomReplay1650 : Numerics.SpanFeatureBounds (atomOwner ⟨1650,by decide⟩) (atomSpan ⟨1650,by decide⟩) (atomLeft ⟨1650,by decide⟩) (atomRight ⟨1650,by decide⟩) := by
  have hs : atomSpan ⟨1650,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1650,by decide⟩ = (⟨434347937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1650,by decide⟩ = (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1650_0_0j0
  · exact n1650_0_0j1
  · exact n1650_0_0j2
  · exact n1650_0_0j3
  · exact n1650_0_0j4
  · exact n1650_0_0j5
  · exact n1650_0_0j6
  · exact n1650_0_0j7
  · exact n1650_0_0j8
  · exact n1650_0_0j9
  · exact n1650_0_0j10
private theorem n1651_0_0j0 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t0
private theorem n1651_0_0j1 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t1
private theorem n1651_0_0j2 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t2
private theorem n1651_0_0j3 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t3
private theorem n1651_0_0j5 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t5
private theorem n1651_0_0j6 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1651_0_0v (fun _ => activeSpan122) n1651_0_0t6
private theorem n1651_0_0j7 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t7
private theorem n1651_0_0j8 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t8
private theorem n1651_0_0j9 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1651_0_0v (by simp) n1651_0_0t9
private theorem n1651_0_0j4 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1651_valid endpointValue1652_valid endpointPass1651_4
private theorem n1651_0_0j10 : SpanFeatureComponent (atomOwner ⟨1651,by decide⟩) 122 (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) (⟨128699347,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1651_valid endpointValue1652_valid endpointPass1651_10
theorem atomReplay1651 : Numerics.SpanFeatureBounds (atomOwner ⟨1651,by decide⟩) (atomSpan ⟨1651,by decide⟩) (atomLeft ⟨1651,by decide⟩) (atomRight ⟨1651,by decide⟩) := by
  have hs : atomSpan ⟨1651,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1651,by decide⟩ = (⟨5559732767,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1651,by decide⟩ = (⟨128699347,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1651_0_0j0
  · exact n1651_0_0j1
  · exact n1651_0_0j2
  · exact n1651_0_0j3
  · exact n1651_0_0j4
  · exact n1651_0_0j5
  · exact n1651_0_0j6
  · exact n1651_0_0j7
  · exact n1651_0_0j8
  · exact n1651_0_0j9
  · exact n1651_0_0j10
private theorem n1652_0_0j0 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t0
private theorem n1652_0_0j1 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t1
private theorem n1652_0_0j2 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t2
private theorem n1652_0_0j3 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t3
private theorem n1652_0_0j5 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t5
private theorem n1652_0_0j6 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1652_0_0v (fun _ => activeSpan122) n1652_0_0t6
private theorem n1652_0_0j7 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t7
private theorem n1652_0_0j8 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t8
private theorem n1652_0_0j9 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1652_0_0v (by simp) n1652_0_0t9
private theorem n1652_0_0j4 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1652_valid endpointValue1653_valid endpointPass1652_4
private theorem n1652_0_0j10 : SpanFeatureComponent (atomOwner ⟨1652,by decide⟩) 122 (⟨128699347,209715200,by decide,by decide⟩ : ℚ) (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1652_valid endpointValue1653_valid endpointPass1652_10
theorem atomReplay1652 : Numerics.SpanFeatureBounds (atomOwner ⟨1652,by decide⟩) (atomSpan ⟨1652,by decide⟩) (atomLeft ⟨1652,by decide⟩) (atomRight ⟨1652,by decide⟩) := by
  have hs : atomSpan ⟨1652,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1652,by decide⟩ = (⟨128699347,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1652,by decide⟩ = (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1652_0_0j0
  · exact n1652_0_0j1
  · exact n1652_0_0j2
  · exact n1652_0_0j3
  · exact n1652_0_0j4
  · exact n1652_0_0j5
  · exact n1652_0_0j6
  · exact n1652_0_0j7
  · exact n1652_0_0j8
  · exact n1652_0_0j9
  · exact n1652_0_0j10
private theorem n1653_0_0j0 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t0
private theorem n1653_0_0j1 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t1
private theorem n1653_0_0j2 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t2
private theorem n1653_0_0j3 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t3
private theorem n1653_0_0j5 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t5
private theorem n1653_0_0j6 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1653_0_0v (fun _ => activeSpan122) n1653_0_0t6
private theorem n1653_0_0j7 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t7
private theorem n1653_0_0j8 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t8
private theorem n1653_0_0j9 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1653_0_0v (by simp) n1653_0_0t9
private theorem n1653_0_0j4 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1653_valid endpointValue1654_valid endpointPass1653_4
private theorem n1653_0_0j10 : SpanFeatureComponent (atomOwner ⟨1653,by decide⟩) 122 (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) (⟨1657,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1653_valid endpointValue1654_valid endpointPass1653_10
theorem atomReplay1653 : Numerics.SpanFeatureBounds (atomOwner ⟨1653,by decide⟩) (atomSpan ⟨1653,by decide⟩) (atomLeft ⟨1653,by decide⟩) (atomRight ⟨1653,by decide⟩) := by
  have hs : atomSpan ⟨1653,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1653,by decide⟩ = (⟨27799453313,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1653,by decide⟩ = (⟨1657,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1653_0_0j0
  · exact n1653_0_0j1
  · exact n1653_0_0j2
  · exact n1653_0_0j3
  · exact n1653_0_0j4
  · exact n1653_0_0j5
  · exact n1653_0_0j6
  · exact n1653_0_0j7
  · exact n1653_0_0j8
  · exact n1653_0_0j9
  · exact n1653_0_0j10
private theorem n1654_0_0j0 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t0
private theorem n1654_0_0j1 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t1
private theorem n1654_0_0j2 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t2
private theorem n1654_0_0j3 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t3
private theorem n1654_0_0j5 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t5
private theorem n1654_0_0j6 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1654_0_0v (fun _ => activeSpan122) n1654_0_0t6
private theorem n1654_0_0j7 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t7
private theorem n1654_0_0j8 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t8
private theorem n1654_0_0j9 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1654_0_0v (by simp) n1654_0_0t9
private theorem n1654_0_0j4 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1654_valid endpointValue1655_valid endpointPass1654_4
private theorem n1654_0_0j10 : SpanFeatureComponent (atomOwner ⟨1654,by decide⟩) 122 (⟨1657,2700,by decide,by decide⟩ : ℚ) (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1654_valid endpointValue1655_valid endpointPass1654_10
theorem atomReplay1654 : Numerics.SpanFeatureBounds (atomOwner ⟨1654,by decide⟩) (atomSpan ⟨1654,by decide⟩) (atomLeft ⟨1654,by decide⟩) (atomRight ⟨1654,by decide⟩) := by
  have hs : atomSpan ⟨1654,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1654,by decide⟩ = (⟨1657,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1654,by decide⟩ = (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1654_0_0j0
  · exact n1654_0_0j1
  · exact n1654_0_0j2
  · exact n1654_0_0j3
  · exact n1654_0_0j4
  · exact n1654_0_0j5
  · exact n1654_0_0j6
  · exact n1654_0_0j7
  · exact n1654_0_0j8
  · exact n1654_0_0j9
  · exact n1654_0_0j10
private theorem n1655_0_0j0 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t0
private theorem n1655_0_0j1 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t1
private theorem n1655_0_0j2 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t2
private theorem n1655_0_0j3 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t3
private theorem n1655_0_0j5 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t5
private theorem n1655_0_0j6 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1655_0_0v (fun _ => activeSpan122) n1655_0_0t6
private theorem n1655_0_0j7 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t7
private theorem n1655_0_0j8 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t8
private theorem n1655_0_0j9 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1655_0_0v (by simp) n1655_0_0t9
private theorem n1655_0_0j4 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1655_valid endpointValue1656_valid endpointPass1655_4
private theorem n1655_0_0j10 : SpanFeatureComponent (atomOwner ⟨1655,by decide⟩) 122 (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) (⟨139003159,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1655_valid endpointValue1656_valid endpointPass1655_10
theorem atomReplay1655 : Numerics.SpanFeatureBounds (atomOwner ⟨1655,by decide⟩) (atomSpan ⟨1655,by decide⟩) (atomLeft ⟨1655,by decide⟩) (atomRight ⟨1655,by decide⟩) := by
  have hs : atomSpan ⟨1655,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1655,by decide⟩ = (⟨1029638509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1655,by decide⟩ = (⟨139003159,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1655_0_0j0
  · exact n1655_0_0j1
  · exact n1655_0_0j2
  · exact n1655_0_0j3
  · exact n1655_0_0j4
  · exact n1655_0_0j5
  · exact n1655_0_0j6
  · exact n1655_0_0j7
  · exact n1655_0_0j8
  · exact n1655_0_0j9
  · exact n1655_0_0j10
private theorem n1656_0_0j0 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t0
private theorem n1656_0_0j1 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t1
private theorem n1656_0_0j2 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t2
private theorem n1656_0_0j3 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t3
private theorem n1656_0_0j5 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t5
private theorem n1656_0_0j6 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1656_0_0v (fun _ => activeSpan122) n1656_0_0t6
private theorem n1656_0_0j7 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t7
private theorem n1656_0_0j8 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t8
private theorem n1656_0_0j9 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1656_0_0v (by simp) n1656_0_0t9
private theorem n1656_0_0j4 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1656_valid endpointValue1657_valid endpointPass1656_4
private theorem n1656_0_0j10 : SpanFeatureComponent (atomOwner ⟨1656,by decide⟩) 122 (⟨139003159,226492416,by decide,by decide⟩ : ℚ) (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1656_valid endpointValue1657_valid endpointPass1656_10
theorem atomReplay1656 : Numerics.SpanFeatureBounds (atomOwner ⟨1656,by decide⟩) (atomSpan ⟨1656,by decide⟩) (atomLeft ⟨1656,by decide⟩) (atomRight ⟨1656,by decide⟩) := by
  have hs : atomSpan ⟨1656,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1656,by decide⟩ = (⟨139003159,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1656,by decide⟩ = (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1656_0_0j0
  · exact n1656_0_0j1
  · exact n1656_0_0j2
  · exact n1656_0_0j3
  · exact n1656_0_0j4
  · exact n1656_0_0j5
  · exact n1656_0_0j6
  · exact n1656_0_0j7
  · exact n1656_0_0j8
  · exact n1656_0_0j9
  · exact n1656_0_0j10
private theorem n1657_0_0j0 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t0
private theorem n1657_0_0j1 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t1
private theorem n1657_0_0j2 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t2
private theorem n1657_0_0j3 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t3
private theorem n1657_0_0j5 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t5
private theorem n1657_0_0j6 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1657_0_0v (fun _ => activeSpan122) n1657_0_0t6
private theorem n1657_0_0j7 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t7
private theorem n1657_0_0j8 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t8
private theorem n1657_0_0j9 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1657_0_0v (by simp) n1657_0_0t9
private theorem n1657_0_0j4 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1657_valid endpointValue1658_valid endpointPass1657_4
private theorem n1657_0_0j10 : SpanFeatureComponent (atomOwner ⟨1657,by decide⟩) 122 (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) (⟨16088781,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1657_valid endpointValue1658_valid endpointPass1657_10
theorem atomReplay1657 : Numerics.SpanFeatureBounds (atomOwner ⟨1657,by decide⟩) (atomSpan ⟨1657,by decide⟩) (atomLeft ⟨1657,by decide⟩) (atomRight ⟨1657,by decide⟩) := by
  have hs : atomSpan ⟨1657,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1657,by decide⟩ = (⟨27801023077,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1657,by decide⟩ = (⟨16088781,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1657_0_0j0
  · exact n1657_0_0j1
  · exact n1657_0_0j2
  · exact n1657_0_0j3
  · exact n1657_0_0j4
  · exact n1657_0_0j5
  · exact n1657_0_0j6
  · exact n1657_0_0j7
  · exact n1657_0_0j8
  · exact n1657_0_0j9
  · exact n1657_0_0j10
private theorem n1658_0_0j0 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t0
private theorem n1658_0_0j1 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t1
private theorem n1658_0_0j2 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t2
private theorem n1658_0_0j3 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t3
private theorem n1658_0_0j5 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t5
private theorem n1658_0_0j6 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1658_0_0v (fun _ => activeSpan122) n1658_0_0t6
private theorem n1658_0_0j7 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t7
private theorem n1658_0_0j8 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t8
private theorem n1658_0_0j9 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1658_0_0v (by simp) n1658_0_0t9
private theorem n1658_0_0j4 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1658_valid endpointValue1659_valid endpointPass1658_4
private theorem n1658_0_0j10 : SpanFeatureComponent (atomOwner ⟨1658,by decide⟩) 122 (⟨16088781,26214400,by decide,by decide⟩ : ℚ) (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1658_valid endpointValue1659_valid endpointPass1658_10
theorem atomReplay1658 : Numerics.SpanFeatureBounds (atomOwner ⟨1658,by decide⟩) (atomSpan ⟨1658,by decide⟩) (atomLeft ⟨1658,by decide⟩) (atomRight ⟨1658,by decide⟩) := by
  have hs : atomSpan ⟨1658,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1658,by decide⟩ = (⟨16088781,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1658,by decide⟩ = (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1658_0_0j0
  · exact n1658_0_0j1
  · exact n1658_0_0j2
  · exact n1658_0_0j3
  · exact n1658_0_0j4
  · exact n1658_0_0j5
  · exact n1658_0_0j6
  · exact n1658_0_0j7
  · exact n1658_0_0j8
  · exact n1658_0_0j9
  · exact n1658_0_0j10
private theorem n1659_0_0j0 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t0
private theorem n1659_0_0j1 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t1
private theorem n1659_0_0j2 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t2
private theorem n1659_0_0j3 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t3
private theorem n1659_0_0j5 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t5
private theorem n1659_0_0j6 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1659_0_0v (fun _ => activeSpan122) n1659_0_0t6
private theorem n1659_0_0j7 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t7
private theorem n1659_0_0j8 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t8
private theorem n1659_0_0j9 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1659_0_0v (by simp) n1659_0_0t9
private theorem n1659_0_0j4 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1659_valid endpointValue1660_valid endpointPass1659_4
private theorem n1659_0_0j10 : SpanFeatureComponent (atomOwner ⟨1659,by decide⟩) 122 (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1659_valid endpointValue1660_valid endpointPass1659_10
theorem atomReplay1659 : Numerics.SpanFeatureBounds (atomOwner ⟨1659,by decide⟩) (atomSpan ⟨1659,by decide⟩) (atomLeft ⟨1659,by decide⟩) (atomRight ⟨1659,by decide⟩) := by
  have hs : atomSpan ⟨1659,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1659,by decide⟩ = (⟨27801803267,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1659,by decide⟩ = (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1659_0_0j0
  · exact n1659_0_0j1
  · exact n1659_0_0j2
  · exact n1659_0_0j3
  · exact n1659_0_0j4
  · exact n1659_0_0j5
  · exact n1659_0_0j6
  · exact n1659_0_0j7
  · exact n1659_0_0j8
  · exact n1659_0_0j9
  · exact n1659_0_0j10
private theorem n1660_0_0j0 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t0
private theorem n1660_0_0j1 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t1
private theorem n1660_0_0j2 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t2
private theorem n1660_0_0j3 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t3
private theorem n1660_0_0j5 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t5
private theorem n1660_0_0j6 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1660_0_0v (fun _ => activeSpan122) n1660_0_0t6
private theorem n1660_0_0j7 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t7
private theorem n1660_0_0j8 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t8
private theorem n1660_0_0j9 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1660_0_0v (by simp) n1660_0_0t9
private theorem n1660_0_0j4 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1660_valid endpointValue1661_valid endpointPass1660_4
private theorem n1660_0_0j10 : SpanFeatureComponent (atomOwner ⟨1660,by decide⟩) 122 (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) (⟨205945039,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1660_valid endpointValue1661_valid endpointPass1660_10
theorem atomReplay1660 : Numerics.SpanFeatureBounds (atomOwner ⟨1660,by decide⟩) (atomSpan ⟨1660,by decide⟩) (atomLeft ⟨1660,by decide⟩) (atomRight ⟨1660,by decide⟩) := by
  have hs : atomSpan ⟨1660,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1660,by decide⟩ = (⟨3475274021,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1660,by decide⟩ = (⟨205945039,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1660_0_0j0
  · exact n1660_0_0j1
  · exact n1660_0_0j2
  · exact n1660_0_0j3
  · exact n1660_0_0j4
  · exact n1660_0_0j5
  · exact n1660_0_0j6
  · exact n1660_0_0j7
  · exact n1660_0_0j8
  · exact n1660_0_0j9
  · exact n1660_0_0j10
private theorem n1661_0_0j0 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t0
private theorem n1661_0_0j1 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t1
private theorem n1661_0_0j2 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t2
private theorem n1661_0_0j3 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t3
private theorem n1661_0_0j5 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t5
private theorem n1661_0_0j6 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1661_0_0v (fun _ => activeSpan122) n1661_0_0t6
private theorem n1661_0_0j7 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t7
private theorem n1661_0_0j8 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t8
private theorem n1661_0_0j9 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1661_0_0v (by simp) n1661_0_0t9
private theorem n1661_0_0j4 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1661_valid endpointValue1662_valid endpointPass1661_4
private theorem n1661_0_0j10 : SpanFeatureComponent (atomOwner ⟨1661,by decide⟩) 122 (⟨205945039,335544320,by decide,by decide⟩ : ℚ) (⟨54302671,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1661_valid endpointValue1662_valid endpointPass1661_10
theorem atomReplay1661 : Numerics.SpanFeatureBounds (atomOwner ⟨1661,by decide⟩) (atomSpan ⟨1661,by decide⟩) (atomLeft ⟨1661,by decide⟩) (atomRight ⟨1661,by decide⟩) := by
  have hs : atomSpan ⟨1661,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1661,by decide⟩ = (⟨205945039,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1661,by decide⟩ = (⟨54302671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1661_0_0j0
  · exact n1661_0_0j1
  · exact n1661_0_0j2
  · exact n1661_0_0j3
  · exact n1661_0_0j4
  · exact n1661_0_0j5
  · exact n1661_0_0j6
  · exact n1661_0_0j7
  · exact n1661_0_0j8
  · exact n1661_0_0j9
  · exact n1661_0_0j10
private theorem n1662_0_0j0 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t0
private theorem n1662_0_0j1 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t1
private theorem n1662_0_0j2 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t2
private theorem n1662_0_0j3 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t3
private theorem n1662_0_0j5 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t5
private theorem n1662_0_0j6 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1662_0_0v (fun _ => activeSpan122) n1662_0_0t6
private theorem n1662_0_0j7 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t7
private theorem n1662_0_0j8 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t8
private theorem n1662_0_0j9 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1662_0_0v (by simp) n1662_0_0t9
private theorem n1662_0_0j4 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1662_valid endpointValue1663_valid endpointPass1662_4
private theorem n1662_0_0j10 : SpanFeatureComponent (atomOwner ⟨1662,by decide⟩) 122 (⟨54302671,88473600,by decide,by decide⟩ : ℚ) (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1662_valid endpointValue1663_valid endpointPass1662_10
theorem atomReplay1662 : Numerics.SpanFeatureBounds (atomOwner ⟨1662,by decide⟩) (atomSpan ⟨1662,by decide⟩) (atomLeft ⟨1662,by decide⟩) (atomRight ⟨1662,by decide⟩) := by
  have hs : atomSpan ⟨1662,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1662,by decide⟩ = (⟨54302671,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1662,by decide⟩ = (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1662_0_0j0
  · exact n1662_0_0j1
  · exact n1662_0_0j2
  · exact n1662_0_0j3
  · exact n1662_0_0j4
  · exact n1662_0_0j5
  · exact n1662_0_0j6
  · exact n1662_0_0j7
  · exact n1662_0_0j8
  · exact n1662_0_0j9
  · exact n1662_0_0j10
private theorem n1663_0_0j0 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t0
private theorem n1663_0_0j1 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t1
private theorem n1663_0_0j2 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t2
private theorem n1663_0_0j3 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t3
private theorem n1663_0_0j5 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t5
private theorem n1663_0_0j6 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1663_0_0v (fun _ => activeSpan122) n1663_0_0t6
private theorem n1663_0_0j7 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t7
private theorem n1663_0_0j8 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t8
private theorem n1663_0_0j9 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1663_0_0v (by simp) n1663_0_0t9
private theorem n1663_0_0j4 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1663_valid endpointValue1664_valid endpointPass1663_4
private theorem n1663_0_0j10 : SpanFeatureComponent (atomOwner ⟨1663,by decide⟩) 122 (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) (⟨128721017,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1663_valid endpointValue1664_valid endpointPass1663_10
theorem atomReplay1663 : Numerics.SpanFeatureBounds (atomOwner ⟨1663,by decide⟩) (atomSpan ⟨1663,by decide⟩) (atomLeft ⟨1663,by decide⟩) (atomRight ⟨1663,by decide⟩) := by
  have hs : atomSpan ⟨1663,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1663,by decide⟩ = (⟨27803354023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1663,by decide⟩ = (⟨128721017,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1663_0_0j0
  · exact n1663_0_0j1
  · exact n1663_0_0j2
  · exact n1663_0_0j3
  · exact n1663_0_0j4
  · exact n1663_0_0j5
  · exact n1663_0_0j6
  · exact n1663_0_0j7
  · exact n1663_0_0j8
  · exact n1663_0_0j9
  · exact n1663_0_0j10

theorem replayPart51 : CoversIndices AtomReplayed 1632 1664 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1632 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1632
  · intro h
    exact atomReplay1633
  · intro h
    exact atomReplay1634
  · intro h
    exact atomReplay1635
  · intro h
    exact atomReplay1636
  · intro h
    exact atomReplay1637
  · intro h
    exact atomReplay1638
  · intro h
    exact atomReplay1639
  · intro h
    exact atomReplay1640
  · intro h
    exact atomReplay1641
  · intro h
    exact atomReplay1642
  · intro h
    exact atomReplay1643
  · intro h
    exact atomReplay1644
  · intro h
    exact atomReplay1645
  · intro h
    exact atomReplay1646
  · intro h
    exact atomReplay1647
  · intro h
    exact atomReplay1648
  · intro h
    exact atomReplay1649
  · intro h
    exact atomReplay1650
  · intro h
    exact atomReplay1651
  · intro h
    exact atomReplay1652
  · intro h
    exact atomReplay1653
  · intro h
    exact atomReplay1654
  · intro h
    exact atomReplay1655
  · intro h
    exact atomReplay1656
  · intro h
    exact atomReplay1657
  · intro h
    exact atomReplay1658
  · intro h
    exact atomReplay1659
  · intro h
    exact atomReplay1660
  · intro h
    exact atomReplay1661
  · intro h
    exact atomReplay1662
  · intro h
    exact atomReplay1663
end Frankl.CertificateFeature
