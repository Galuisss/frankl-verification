import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part053
import Frankl.CertificateFeatureReplay.Part051
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1696_0_0j0 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t0
private theorem n1696_0_0j1 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t1
private theorem n1696_0_0j2 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t2
private theorem n1696_0_0j3 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t3
private theorem n1696_0_0j5 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t5
private theorem n1696_0_0j6 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1696_0_0v (fun _ => activeSpan122) n1696_0_0t6
private theorem n1696_0_0j7 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t7
private theorem n1696_0_0j8 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t8
private theorem n1696_0_0j9 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1696_0_0v (by simp) n1696_0_0t9
private theorem n1696_0_0j4 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1696_valid endpointValue1697_valid endpointPass1696_4
private theorem n1696_0_0j10 : SpanFeatureComponent (atomOwner ⟨1696,by decide⟩) 122 (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1696_valid endpointValue1697_valid endpointPass1696_10
theorem atomReplay1696 : Numerics.SpanFeatureBounds (atomOwner ⟨1696,by decide⟩) (atomSpan ⟨1696,by decide⟩) (atomLeft ⟨1696,by decide⟩) (atomRight ⟨1696,by decide⟩) := by
  have hs : atomSpan ⟨1696,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1696,by decide⟩ = (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1696,by decide⟩ = (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1696_0_0j0
  · exact n1696_0_0j1
  · exact n1696_0_0j2
  · exact n1696_0_0j3
  · exact n1696_0_0j4
  · exact n1696_0_0j5
  · exact n1696_0_0j6
  · exact n1696_0_0j7
  · exact n1696_0_0j8
  · exact n1696_0_0j9
  · exact n1696_0_0j10
private theorem n1697_0_0j0 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t0
private theorem n1697_0_0j1 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t1
private theorem n1697_0_0j2 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t2
private theorem n1697_0_0j3 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t3
private theorem n1697_0_0j5 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t5
private theorem n1697_0_0j6 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1697_0_0v (fun _ => activeSpan122) n1697_0_0t6
private theorem n1697_0_0j7 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t7
private theorem n1697_0_0j8 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t8
private theorem n1697_0_0j9 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1697_0_0v (by simp) n1697_0_0t9
private theorem n1697_0_0j4 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1697_valid endpointValue1698_valid endpointPass1697_4
private theorem n1697_0_0j10 : SpanFeatureComponent (atomOwner ⟨1697,by decide⟩) 122 (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) (⟨434629997,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1697_valid endpointValue1698_valid endpointPass1697_10
theorem atomReplay1697 : Numerics.SpanFeatureBounds (atomOwner ⟨1697,by decide⟩) (atomSpan ⟨1697,by decide⟩) (atomLeft ⟨1697,by decide⟩) (atomRight ⟨1697,by decide⟩) := by
  have hs : atomSpan ⟨1697,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1697,by decide⟩ = (⟨1030220951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1697,by decide⟩ = (⟨434629997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1697_0_0j0
  · exact n1697_0_0j1
  · exact n1697_0_0j2
  · exact n1697_0_0j3
  · exact n1697_0_0j4
  · exact n1697_0_0j5
  · exact n1697_0_0j6
  · exact n1697_0_0j7
  · exact n1697_0_0j8
  · exact n1697_0_0j9
  · exact n1697_0_0j10
private theorem n1698_0_0j0 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t0
private theorem n1698_0_0j1 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t1
private theorem n1698_0_0j2 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t2
private theorem n1698_0_0j3 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t3
private theorem n1698_0_0j5 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t5
private theorem n1698_0_0j6 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1698_0_0v (fun _ => activeSpan122) n1698_0_0t6
private theorem n1698_0_0j7 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t7
private theorem n1698_0_0j8 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t8
private theorem n1698_0_0j9 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1698_0_0v (by simp) n1698_0_0t9
private theorem n1698_0_0j4 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1698_valid endpointValue1699_valid endpointPass1698_4
private theorem n1698_0_0j10 : SpanFeatureComponent (atomOwner ⟨1698,by decide⟩) 122 (⟨434629997,707788800,by decide,by decide⟩ : ℚ) (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1698_valid endpointValue1699_valid endpointPass1698_10
theorem atomReplay1698 : Numerics.SpanFeatureBounds (atomOwner ⟨1698,by decide⟩) (atomSpan ⟨1698,by decide⟩) (atomLeft ⟨1698,by decide⟩) (atomRight ⟨1698,by decide⟩) := by
  have hs : atomSpan ⟨1698,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1698,by decide⟩ = (⟨434629997,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1698,by decide⟩ = (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1698_0_0j0
  · exact n1698_0_0j1
  · exact n1698_0_0j2
  · exact n1698_0_0j3
  · exact n1698_0_0j4
  · exact n1698_0_0j5
  · exact n1698_0_0j6
  · exact n1698_0_0j7
  · exact n1698_0_0j8
  · exact n1698_0_0j9
  · exact n1698_0_0j10
private theorem n1699_0_0j0 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t0
private theorem n1699_0_0j1 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t1
private theorem n1699_0_0j2 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t2
private theorem n1699_0_0j3 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t3
private theorem n1699_0_0j5 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t5
private theorem n1699_0_0j6 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1699_0_0v (fun _ => activeSpan122) n1699_0_0t6
private theorem n1699_0_0j7 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t7
private theorem n1699_0_0j8 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t8
private theorem n1699_0_0j9 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1699_0_0v (by simp) n1699_0_0t9
private theorem n1699_0_0j4 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1699_valid endpointValue1700_valid endpointPass1699_4
private theorem n1699_0_0j10 : SpanFeatureComponent (atomOwner ⟨1699,by decide⟩) 122 (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) (⟨128782523,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1699_valid endpointValue1700_valid endpointPass1699_10
theorem atomReplay1699 : Numerics.SpanFeatureBounds (atomOwner ⟨1699,by decide⟩) (atomSpan ⟨1699,by decide⟩) (atomLeft ⟨1699,by decide⟩) (atomRight ⟨1699,by decide⟩) := by
  have hs : atomSpan ⟨1699,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1699,by decide⟩ = (⟨27816672907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1699,by decide⟩ = (⟨128782523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1699_0_0j0
  · exact n1699_0_0j1
  · exact n1699_0_0j2
  · exact n1699_0_0j3
  · exact n1699_0_0j4
  · exact n1699_0_0j5
  · exact n1699_0_0j6
  · exact n1699_0_0j7
  · exact n1699_0_0j8
  · exact n1699_0_0j9
  · exact n1699_0_0j10
private theorem n1700_0_0j0 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t0
private theorem n1700_0_0j1 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t1
private theorem n1700_0_0j2 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t2
private theorem n1700_0_0j3 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t3
private theorem n1700_0_0j5 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t5
private theorem n1700_0_0j6 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1700_0_0v (fun _ => activeSpan122) n1700_0_0t6
private theorem n1700_0_0j7 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t7
private theorem n1700_0_0j8 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t8
private theorem n1700_0_0j9 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1700_0_0v (by simp) n1700_0_0t9
private theorem n1700_0_0j4 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1700_valid endpointValue1701_valid endpointPass1700_4
private theorem n1700_0_0j10 : SpanFeatureComponent (atomOwner ⟨1700,by decide⟩) 122 (⟨128782523,209715200,by decide,by decide⟩ : ℚ) (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1700_valid endpointValue1701_valid endpointPass1700_10
theorem atomReplay1700 : Numerics.SpanFeatureBounds (atomOwner ⟨1700,by decide⟩) (atomSpan ⟨1700,by decide⟩) (atomLeft ⟨1700,by decide⟩) (atomRight ⟨1700,by decide⟩) := by
  have hs : atomSpan ⟨1700,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1700,by decide⟩ = (⟨128782523,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1700,by decide⟩ = (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1700_0_0j0
  · exact n1700_0_0j1
  · exact n1700_0_0j2
  · exact n1700_0_0j3
  · exact n1700_0_0j4
  · exact n1700_0_0j5
  · exact n1700_0_0j6
  · exact n1700_0_0j7
  · exact n1700_0_0j8
  · exact n1700_0_0j9
  · exact n1700_0_0j10
private theorem n1701_0_0j0 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t0
private theorem n1701_0_0j1 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t1
private theorem n1701_0_0j2 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t2
private theorem n1701_0_0j3 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t3
private theorem n1701_0_0j5 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t5
private theorem n1701_0_0j6 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1701_0_0v (fun _ => activeSpan122) n1701_0_0t6
private theorem n1701_0_0j7 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t7
private theorem n1701_0_0j8 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t8
private theorem n1701_0_0j9 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1701_0_0v (by simp) n1701_0_0t9
private theorem n1701_0_0j4 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1701_valid endpointValue1702_valid endpointPass1701_4
private theorem n1701_0_0j10 : SpanFeatureComponent (atomOwner ⟨1701,by decide⟩) 122 (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) (⟨6791437,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1701_valid endpointValue1702_valid endpointPass1701_10
theorem atomReplay1701 : Numerics.SpanFeatureBounds (atomOwner ⟨1701,by decide⟩) (atomSpan ⟨1701,by decide⟩) (atomLeft ⟨1701,by decide⟩) (atomRight ⟨1701,by decide⟩) := by
  have hs : atomSpan ⟨1701,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1701,by decide⟩ = (⟨5563475197,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1701,by decide⟩ = (⟨6791437,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1701_0_0j0
  · exact n1701_0_0j1
  · exact n1701_0_0j2
  · exact n1701_0_0j3
  · exact n1701_0_0j4
  · exact n1701_0_0j5
  · exact n1701_0_0j6
  · exact n1701_0_0j7
  · exact n1701_0_0j8
  · exact n1701_0_0j9
  · exact n1701_0_0j10
private theorem n1702_0_0j0 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t0
private theorem n1702_0_0j1 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t1
private theorem n1702_0_0j2 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t2
private theorem n1702_0_0j3 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t3
private theorem n1702_0_0j5 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t5
private theorem n1702_0_0j6 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1702_0_0v (fun _ => activeSpan122) n1702_0_0t6
private theorem n1702_0_0j7 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t7
private theorem n1702_0_0j8 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t8
private theorem n1702_0_0j9 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1702_0_0v (by simp) n1702_0_0t9
private theorem n1702_0_0j4 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1702_valid endpointValue1703_valid endpointPass1702_4
private theorem n1702_0_0j10 : SpanFeatureComponent (atomOwner ⟨1702,by decide⟩) 122 (⟨6791437,11059200,by decide,by decide⟩ : ℚ) (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1702_valid endpointValue1703_valid endpointPass1702_10
theorem atomReplay1702 : Numerics.SpanFeatureBounds (atomOwner ⟨1702,by decide⟩) (atomSpan ⟨1702,by decide⟩) (atomLeft ⟨1702,by decide⟩) (atomRight ⟨1702,by decide⟩) := by
  have hs : atomSpan ⟨1702,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1702,by decide⟩ = (⟨6791437,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1702,by decide⟩ = (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1702_0_0j0
  · exact n1702_0_0j1
  · exact n1702_0_0j2
  · exact n1702_0_0j3
  · exact n1702_0_0j4
  · exact n1702_0_0j5
  · exact n1702_0_0j6
  · exact n1702_0_0j7
  · exact n1702_0_0j8
  · exact n1702_0_0j9
  · exact n1702_0_0j10
private theorem n1703_0_0j0 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t0
private theorem n1703_0_0j1 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t1
private theorem n1703_0_0j2 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t2
private theorem n1703_0_0j3 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t3
private theorem n1703_0_0j5 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t5
private theorem n1703_0_0j6 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1703_0_0v (fun _ => activeSpan122) n1703_0_0t6
private theorem n1703_0_0j7 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t7
private theorem n1703_0_0j8 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t8
private theorem n1703_0_0j9 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1703_0_0v (by simp) n1703_0_0t9
private theorem n1703_0_0j4 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1703_valid endpointValue1704_valid endpointPass1703_4
private theorem n1703_0_0j10 : SpanFeatureComponent (atomOwner ⟨1703,by decide⟩) 122 (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1703_valid endpointValue1704_valid endpointPass1703_10
theorem atomReplay1703 : Numerics.SpanFeatureBounds (atomOwner ⟨1703,by decide⟩) (atomSpan ⟨1703,by decide⟩) (atomLeft ⟨1703,by decide⟩) (atomRight ⟨1703,by decide⟩) := by
  have hs : atomSpan ⟨1703,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1703,by decide⟩ = (⟨1030299069,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1703,by decide⟩ = (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1703_0_0j0
  · exact n1703_0_0j1
  · exact n1703_0_0j2
  · exact n1703_0_0j3
  · exact n1703_0_0j4
  · exact n1703_0_0j5
  · exact n1703_0_0j6
  · exact n1703_0_0j7
  · exact n1703_0_0j8
  · exact n1703_0_0j9
  · exact n1703_0_0j10
private theorem n1704_0_0j0 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t0
private theorem n1704_0_0j1 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t1
private theorem n1704_0_0j2 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t2
private theorem n1704_0_0j3 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t3
private theorem n1704_0_0j5 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t5
private theorem n1704_0_0j6 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1704_0_0v (fun _ => activeSpan122) n1704_0_0t6
private theorem n1704_0_0j7 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t7
private theorem n1704_0_0j8 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t8
private theorem n1704_0_0j9 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1704_0_0v (by simp) n1704_0_0t9
private theorem n1704_0_0j4 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1704_valid endpointValue1705_valid endpointPass1704_4
private theorem n1704_0_0j10 : SpanFeatureComponent (atomOwner ⟨1704,by decide⟩) 122 (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1704_valid endpointValue1705_valid endpointPass1704_10
theorem atomReplay1704 : Numerics.SpanFeatureBounds (atomOwner ⟨1704,by decide⟩) (atomSpan ⟨1704,by decide⟩) (atomLeft ⟨1704,by decide⟩) (atomRight ⟨1704,by decide⟩) := by
  have hs : atomSpan ⟨1704,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1704,by decide⟩ = (⟨3477302839,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1704,by decide⟩ = (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1704_0_0j0
  · exact n1704_0_0j1
  · exact n1704_0_0j2
  · exact n1704_0_0j3
  · exact n1704_0_0j4
  · exact n1704_0_0j5
  · exact n1704_0_0j6
  · exact n1704_0_0j7
  · exact n1704_0_0j8
  · exact n1704_0_0j9
  · exact n1704_0_0j10
private theorem n1705_0_0j0 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t0
private theorem n1705_0_0j1 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t1
private theorem n1705_0_0j2 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t2
private theorem n1705_0_0j3 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t3
private theorem n1705_0_0j5 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t5
private theorem n1705_0_0j6 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1705_0_0v (fun _ => activeSpan122) n1705_0_0t6
private theorem n1705_0_0j7 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t7
private theorem n1705_0_0j8 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t8
private theorem n1705_0_0j9 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1705_0_0v (by simp) n1705_0_0t9
private theorem n1705_0_0j4 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1705_valid endpointValue1706_valid endpointPass1705_4
private theorem n1705_0_0j10 : SpanFeatureComponent (atomOwner ⟨1705,by decide⟩) 122 (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) (⟨643961,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1705_valid endpointValue1706_valid endpointPass1705_10
theorem atomReplay1705 : Numerics.SpanFeatureBounds (atomOwner ⟨1705,by decide⟩) (atomSpan ⟨1705,by decide⟩) (atomLeft ⟨1705,by decide⟩) (atomRight ⟨1705,by decide⟩) := by
  have hs : atomSpan ⟨1705,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1705,by decide⟩ = (⟨27818769493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1705,by decide⟩ = (⟨643961,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1705_0_0j0
  · exact n1705_0_0j1
  · exact n1705_0_0j2
  · exact n1705_0_0j3
  · exact n1705_0_0j4
  · exact n1705_0_0j5
  · exact n1705_0_0j6
  · exact n1705_0_0j7
  · exact n1705_0_0j8
  · exact n1705_0_0j9
  · exact n1705_0_0j10
private theorem n1706_0_0j0 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t0
private theorem n1706_0_0j1 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t1
private theorem n1706_0_0j2 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t2
private theorem n1706_0_0j3 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t3
private theorem n1706_0_0j5 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t5
private theorem n1706_0_0j6 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1706_0_0v (fun _ => activeSpan122) n1706_0_0t6
private theorem n1706_0_0j7 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t7
private theorem n1706_0_0j8 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t8
private theorem n1706_0_0j9 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1706_0_0v (by simp) n1706_0_0t9
private theorem n1706_0_0j4 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1706_valid endpointValue1707_valid endpointPass1706_4
private theorem n1706_0_0j10 : SpanFeatureComponent (atomOwner ⟨1706,by decide⟩) 122 (⟨643961,1048576,by decide,by decide⟩ : ℚ) (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1706_valid endpointValue1707_valid endpointPass1706_10
theorem atomReplay1706 : Numerics.SpanFeatureBounds (atomOwner ⟨1706,by decide⟩) (atomSpan ⟨1706,by decide⟩) (atomLeft ⟨1706,by decide⟩) (atomRight ⟨1706,by decide⟩) := by
  have hs : atomSpan ⟨1706,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1706,by decide⟩ = (⟨643961,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1706,by decide⟩ = (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1706_0_0j0
  · exact n1706_0_0j1
  · exact n1706_0_0j2
  · exact n1706_0_0j3
  · exact n1706_0_0j4
  · exact n1706_0_0j5
  · exact n1706_0_0j6
  · exact n1706_0_0j7
  · exact n1706_0_0j8
  · exact n1706_0_0j9
  · exact n1706_0_0j10
private theorem n1707_0_0j0 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t0
private theorem n1707_0_0j1 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t1
private theorem n1707_0_0j2 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t2
private theorem n1707_0_0j3 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t3
private theorem n1707_0_0j5 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t5
private theorem n1707_0_0j6 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1707_0_0v (fun _ => activeSpan122) n1707_0_0t6
private theorem n1707_0_0j7 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t7
private theorem n1707_0_0j8 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t8
private theorem n1707_0_0j9 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1707_0_0v (by simp) n1707_0_0t9
private theorem n1707_0_0j4 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1707_valid endpointValue1708_valid endpointPass1707_4
private theorem n1707_0_0j10 : SpanFeatureComponent (atomOwner ⟨1707,by decide⟩) 122 (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1707_valid endpointValue1708_valid endpointPass1707_10
theorem atomReplay1707 : Numerics.SpanFeatureBounds (atomOwner ⟨1707,by decide⟩) (atomSpan ⟨1707,by decide⟩) (atomLeft ⟨1707,by decide⟩) (atomRight ⟨1707,by decide⟩) := by
  have hs : atomSpan ⟨1707,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1707,by decide⟩ = (⟨27819459827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1707,by decide⟩ = (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1707_0_0j0
  · exact n1707_0_0j1
  · exact n1707_0_0j2
  · exact n1707_0_0j3
  · exact n1707_0_0j4
  · exact n1707_0_0j5
  · exact n1707_0_0j6
  · exact n1707_0_0j7
  · exact n1707_0_0j8
  · exact n1707_0_0j9
  · exact n1707_0_0j10
private theorem n1708_0_0j0 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t0
private theorem n1708_0_0j1 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t1
private theorem n1708_0_0j2 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t2
private theorem n1708_0_0j3 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t3
private theorem n1708_0_0j5 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t5
private theorem n1708_0_0j6 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1708_0_0v (fun _ => activeSpan122) n1708_0_0t6
private theorem n1708_0_0j7 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t7
private theorem n1708_0_0j8 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t8
private theorem n1708_0_0j9 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1708_0_0v (by simp) n1708_0_0t9
private theorem n1708_0_0j4 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1708_valid endpointValue1709_valid endpointPass1708_4
private theorem n1708_0_0j10 : SpanFeatureComponent (atomOwner ⟨1708,by decide⟩) 122 (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1708_valid endpointValue1709_valid endpointPass1708_10
theorem atomReplay1708 : Numerics.SpanFeatureBounds (atomOwner ⟨1708,by decide⟩) (atomSpan ⟨1708,by decide⟩) (atomLeft ⟨1708,by decide⟩) (atomRight ⟨1708,by decide⟩) := by
  have hs : atomSpan ⟨1708,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1708,by decide⟩ = (⟨3477475421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1708,by decide⟩ = (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1708_0_0j0
  · exact n1708_0_0j1
  · exact n1708_0_0j2
  · exact n1708_0_0j3
  · exact n1708_0_0j4
  · exact n1708_0_0j5
  · exact n1708_0_0j6
  · exact n1708_0_0j7
  · exact n1708_0_0j8
  · exact n1708_0_0j9
  · exact n1708_0_0j10
private theorem n1709_0_0j0 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t0
private theorem n1709_0_0j1 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t1
private theorem n1709_0_0j2 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t2
private theorem n1709_0_0j3 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t3
private theorem n1709_0_0j5 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t5
private theorem n1709_0_0j6 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1709_0_0v (fun _ => activeSpan122) n1709_0_0t6
private theorem n1709_0_0j7 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t7
private theorem n1709_0_0j8 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t8
private theorem n1709_0_0j9 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1709_0_0v (by simp) n1709_0_0t9
private theorem n1709_0_0j4 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1709_valid endpointValue1710_valid endpointPass1709_4
private theorem n1709_0_0j10 : SpanFeatureComponent (atomOwner ⟨1709,by decide⟩) 122 (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) (⟨54336889,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1709_valid endpointValue1710_valid endpointPass1709_10
theorem atomReplay1709 : Numerics.SpanFeatureBounds (atomOwner ⟨1709,by decide⟩) (atomSpan ⟨1709,by decide⟩) (atomLeft ⟨1709,by decide⟩) (atomRight ⟨1709,by decide⟩) := by
  have hs : atomSpan ⟨1709,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1709,by decide⟩ = (⟨1030375771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1709,by decide⟩ = (⟨54336889,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1709_0_0j0
  · exact n1709_0_0j1
  · exact n1709_0_0j2
  · exact n1709_0_0j3
  · exact n1709_0_0j4
  · exact n1709_0_0j5
  · exact n1709_0_0j6
  · exact n1709_0_0j7
  · exact n1709_0_0j8
  · exact n1709_0_0j9
  · exact n1709_0_0j10
private theorem n1710_0_0j0 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t0
private theorem n1710_0_0j1 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t1
private theorem n1710_0_0j2 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t2
private theorem n1710_0_0j3 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t3
private theorem n1710_0_0j5 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t5
private theorem n1710_0_0j6 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1710_0_0v (fun _ => activeSpan122) n1710_0_0t6
private theorem n1710_0_0j7 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t7
private theorem n1710_0_0j8 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t8
private theorem n1710_0_0j9 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1710_0_0v (by simp) n1710_0_0t9
private theorem n1710_0_0j4 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1710_valid endpointValue1711_valid endpointPass1710_4
private theorem n1710_0_0j10 : SpanFeatureComponent (atomOwner ⟨1710,by decide⟩) 122 (⟨54336889,88473600,by decide,by decide⟩ : ℚ) (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1710_valid endpointValue1711_valid endpointPass1710_10
theorem atomReplay1710 : Numerics.SpanFeatureBounds (atomOwner ⟨1710,by decide⟩) (atomSpan ⟨1710,by decide⟩) (atomLeft ⟨1710,by decide⟩) (atomRight ⟨1710,by decide⟩) := by
  have hs : atomSpan ⟨1710,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1710,by decide⟩ = (⟨54336889,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1710,by decide⟩ = (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1710_0_0j0
  · exact n1710_0_0j1
  · exact n1710_0_0j2
  · exact n1710_0_0j3
  · exact n1710_0_0j4
  · exact n1710_0_0j5
  · exact n1710_0_0j6
  · exact n1710_0_0j7
  · exact n1710_0_0j8
  · exact n1710_0_0j9
  · exact n1710_0_0j10
private theorem n1711_0_0j0 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t0
private theorem n1711_0_0j1 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t1
private theorem n1711_0_0j2 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t2
private theorem n1711_0_0j3 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t3
private theorem n1711_0_0j5 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t5
private theorem n1711_0_0j6 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1711_0_0v (fun _ => activeSpan122) n1711_0_0t6
private theorem n1711_0_0j7 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t7
private theorem n1711_0_0j8 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t8
private theorem n1711_0_0j9 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1711_0_0v (by simp) n1711_0_0t9
private theorem n1711_0_0j4 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1711_valid endpointValue1712_valid endpointPass1711_4
private theorem n1711_0_0j10 : SpanFeatureComponent (atomOwner ⟨1711,by decide⟩) 122 (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) (⟨128801697,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1711_valid endpointValue1712_valid endpointPass1711_10
theorem atomReplay1711 : Numerics.SpanFeatureBounds (atomOwner ⟨1711,by decide⟩) (atomSpan ⟨1711,by decide⟩) (atomLeft ⟨1711,by decide⟩) (atomRight ⟨1711,by decide⟩) := by
  have hs : atomSpan ⟨1711,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1711,by decide⟩ = (⟨5564165483,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1711,by decide⟩ = (⟨128801697,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1711_0_0j0
  · exact n1711_0_0j1
  · exact n1711_0_0j2
  · exact n1711_0_0j3
  · exact n1711_0_0j4
  · exact n1711_0_0j5
  · exact n1711_0_0j6
  · exact n1711_0_0j7
  · exact n1711_0_0j8
  · exact n1711_0_0j9
  · exact n1711_0_0j10
private theorem n1712_0_0j0 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t0
private theorem n1712_0_0j1 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t1
private theorem n1712_0_0j2 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t2
private theorem n1712_0_0j3 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t3
private theorem n1712_0_0j5 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t5
private theorem n1712_0_0j6 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1712_0_0v (fun _ => activeSpan122) n1712_0_0t6
private theorem n1712_0_0j7 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t7
private theorem n1712_0_0j8 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t8
private theorem n1712_0_0j9 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1712_0_0v (by simp) n1712_0_0t9
private theorem n1712_0_0j4 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1712_valid endpointValue1713_valid endpointPass1712_4
private theorem n1712_0_0j10 : SpanFeatureComponent (atomOwner ⟨1712,by decide⟩) 122 (⟨128801697,209715200,by decide,by decide⟩ : ℚ) (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1712_valid endpointValue1713_valid endpointPass1712_10
theorem atomReplay1712 : Numerics.SpanFeatureBounds (atomOwner ⟨1712,by decide⟩) (atomSpan ⟨1712,by decide⟩) (atomLeft ⟨1712,by decide⟩) (atomRight ⟨1712,by decide⟩) := by
  have hs : atomSpan ⟨1712,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1712,by decide⟩ = (⟨128801697,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1712,by decide⟩ = (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1712_0_0j0
  · exact n1712_0_0j1
  · exact n1712_0_0j2
  · exact n1712_0_0j3
  · exact n1712_0_0j4
  · exact n1712_0_0j5
  · exact n1712_0_0j6
  · exact n1712_0_0j7
  · exact n1712_0_0j8
  · exact n1712_0_0j9
  · exact n1712_0_0j10
private theorem n1713_0_0j0 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t0
private theorem n1713_0_0j1 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t1
private theorem n1713_0_0j2 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t2
private theorem n1713_0_0j3 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t3
private theorem n1713_0_0j5 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t5
private theorem n1713_0_0j6 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1713_0_0v (fun _ => activeSpan122) n1713_0_0t6
private theorem n1713_0_0j7 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t7
private theorem n1713_0_0j8 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t8
private theorem n1713_0_0j9 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1713_0_0v (by simp) n1713_0_0t9
private theorem n1713_0_0j4 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1713_valid endpointValue1714_valid endpointPass1713_4
private theorem n1713_0_0j10 : SpanFeatureComponent (atomOwner ⟨1713,by decide⟩) 122 (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) (⟨434716273,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1713_valid endpointValue1714_valid endpointPass1713_10
theorem atomReplay1713 : Numerics.SpanFeatureBounds (atomOwner ⟨1713,by decide⟩) (atomSpan ⟨1713,by decide⟩) (atomLeft ⟨1713,by decide⟩) (atomRight ⟨1713,by decide⟩) := by
  have hs : atomSpan ⟨1713,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1713,by decide⟩ = (⟨27821504573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1713,by decide⟩ = (⟨434716273,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1713_0_0j0
  · exact n1713_0_0j1
  · exact n1713_0_0j2
  · exact n1713_0_0j3
  · exact n1713_0_0j4
  · exact n1713_0_0j5
  · exact n1713_0_0j6
  · exact n1713_0_0j7
  · exact n1713_0_0j8
  · exact n1713_0_0j9
  · exact n1713_0_0j10
private theorem n1714_0_0j0 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t0
private theorem n1714_0_0j1 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t1
private theorem n1714_0_0j2 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t2
private theorem n1714_0_0j3 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t3
private theorem n1714_0_0j5 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t5
private theorem n1714_0_0j6 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1714_0_0v (fun _ => activeSpan122) n1714_0_0t6
private theorem n1714_0_0j7 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t7
private theorem n1714_0_0j8 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t8
private theorem n1714_0_0j9 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1714_0_0v (by simp) n1714_0_0t9
private theorem n1714_0_0j4 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1714_valid endpointValue1715_valid endpointPass1714_4
private theorem n1714_0_0j10 : SpanFeatureComponent (atomOwner ⟨1714,by decide⟩) 122 (⟨434716273,707788800,by decide,by decide⟩ : ℚ) (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1714_valid endpointValue1715_valid endpointPass1714_10
theorem atomReplay1714 : Numerics.SpanFeatureBounds (atomOwner ⟨1714,by decide⟩) (atomSpan ⟨1714,by decide⟩) (atomLeft ⟨1714,by decide⟩) (atomRight ⟨1714,by decide⟩) := by
  have hs : atomSpan ⟨1714,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1714,by decide⟩ = (⟨434716273,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1714,by decide⟩ = (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1714_0_0j0
  · exact n1714_0_0j1
  · exact n1714_0_0j2
  · exact n1714_0_0j3
  · exact n1714_0_0j4
  · exact n1714_0_0j5
  · exact n1714_0_0j6
  · exact n1714_0_0j7
  · exact n1714_0_0j8
  · exact n1714_0_0j9
  · exact n1714_0_0j10
private theorem n1715_0_0j0 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t0
private theorem n1715_0_0j1 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t1
private theorem n1715_0_0j2 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t2
private theorem n1715_0_0j3 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t3
private theorem n1715_0_0j5 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t5
private theorem n1715_0_0j6 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1715_0_0v (fun _ => activeSpan122) n1715_0_0t6
private theorem n1715_0_0j7 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t7
private theorem n1715_0_0j8 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t8
private theorem n1715_0_0j9 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1715_0_0v (by simp) n1715_0_0t9
private theorem n1715_0_0j4 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1715_valid endpointValue1716_valid endpointPass1715_4
private theorem n1715_0_0j10 : SpanFeatureComponent (atomOwner ⟨1715,by decide⟩) 122 (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1715_valid endpointValue1716_valid endpointPass1715_10
theorem atomReplay1715 : Numerics.SpanFeatureBounds (atomOwner ⟨1715,by decide⟩) (atomSpan ⟨1715,by decide⟩) (atomLeft ⟨1715,by decide⟩) (atomRight ⟨1715,by decide⟩) := by
  have hs : atomSpan ⟨1715,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1715,by decide⟩ = (⟨1030451009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1715,by decide⟩ = (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1715_0_0j0
  · exact n1715_0_0j1
  · exact n1715_0_0j2
  · exact n1715_0_0j3
  · exact n1715_0_0j4
  · exact n1715_0_0j5
  · exact n1715_0_0j6
  · exact n1715_0_0j7
  · exact n1715_0_0j8
  · exact n1715_0_0j9
  · exact n1715_0_0j10
private theorem n1716_0_0j0 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t0
private theorem n1716_0_0j1 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t1
private theorem n1716_0_0j2 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t2
private theorem n1716_0_0j3 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t3
private theorem n1716_0_0j5 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t5
private theorem n1716_0_0j6 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1716_0_0v (fun _ => activeSpan122) n1716_0_0t6
private theorem n1716_0_0j7 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t7
private theorem n1716_0_0j8 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t8
private theorem n1716_0_0j9 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1716_0_0v (by simp) n1716_0_0t9
private theorem n1716_0_0j4 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1716_valid endpointValue1717_valid endpointPass1716_4
private theorem n1716_0_0j10 : SpanFeatureComponent (atomOwner ⟨1716,by decide⟩) 122 (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1716_valid endpointValue1717_valid endpointPass1716_10
theorem atomReplay1716 : Numerics.SpanFeatureBounds (atomOwner ⟨1716,by decide⟩) (atomSpan ⟨1716,by decide⟩) (atomLeft ⟨1716,by decide⟩) (atomRight ⟨1716,by decide⟩) := by
  have hs : atomSpan ⟨1716,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1716,by decide⟩ = (⟨695562797,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1716,by decide⟩ = (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1716_0_0j0
  · exact n1716_0_0j1
  · exact n1716_0_0j2
  · exact n1716_0_0j3
  · exact n1716_0_0j4
  · exact n1716_0_0j5
  · exact n1716_0_0j6
  · exact n1716_0_0j7
  · exact n1716_0_0j8
  · exact n1716_0_0j9
  · exact n1716_0_0j10
private theorem n1717_0_0j0 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t0
private theorem n1717_0_0j1 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t1
private theorem n1717_0_0j2 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t2
private theorem n1717_0_0j3 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t3
private theorem n1717_0_0j5 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t5
private theorem n1717_0_0j6 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1717_0_0v (fun _ => activeSpan122) n1717_0_0t6
private theorem n1717_0_0j7 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t7
private theorem n1717_0_0j8 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t8
private theorem n1717_0_0j9 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1717_0_0v (by simp) n1717_0_0t9
private theorem n1717_0_0j4 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1717_valid endpointValue1718_valid endpointPass1717_4
private theorem n1717_0_0j10 : SpanFeatureComponent (atomOwner ⟨1717,by decide⟩) 122 (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) (⟨3931,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1717_valid endpointValue1718_valid endpointPass1717_10
theorem atomReplay1717 : Numerics.SpanFeatureBounds (atomOwner ⟨1717,by decide⟩) (atomSpan ⟨1717,by decide⟩) (atomLeft ⟨1717,by decide⟩) (atomRight ⟨1717,by decide⟩) := by
  have hs : atomSpan ⟨1717,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1717,by decide⟩ = (⟨27822845377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1717,by decide⟩ = (⟨3931,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1717_0_0j0
  · exact n1717_0_0j1
  · exact n1717_0_0j2
  · exact n1717_0_0j3
  · exact n1717_0_0j4
  · exact n1717_0_0j5
  · exact n1717_0_0j6
  · exact n1717_0_0j7
  · exact n1717_0_0j8
  · exact n1717_0_0j9
  · exact n1717_0_0j10
private theorem n1718_0_0j0 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t0
private theorem n1718_0_0j1 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t1
private theorem n1718_0_0j2 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t2
private theorem n1718_0_0j3 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t3
private theorem n1718_0_0j5 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t5
private theorem n1718_0_0j6 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1718_0_0v (fun _ => activeSpan122) n1718_0_0t6
private theorem n1718_0_0j7 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t7
private theorem n1718_0_0j8 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t8
private theorem n1718_0_0j9 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1718_0_0v (by simp) n1718_0_0t9
private theorem n1718_0_0j4 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1718_valid endpointValue1719_valid endpointPass1718_4
private theorem n1718_0_0j10 : SpanFeatureComponent (atomOwner ⟨1718,by decide⟩) 122 (⟨3931,6400,by decide,by decide⟩ : ℚ) (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1718_valid endpointValue1719_valid endpointPass1718_10
theorem atomReplay1718 : Numerics.SpanFeatureBounds (atomOwner ⟨1718,by decide⟩) (atomSpan ⟨1718,by decide⟩) (atomLeft ⟨1718,by decide⟩) (atomRight ⟨1718,by decide⟩) := by
  have hs : atomSpan ⟨1718,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1718,by decide⟩ = (⟨3931,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1718,by decide⟩ = (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1718_0_0j0
  · exact n1718_0_0j1
  · exact n1718_0_0j2
  · exact n1718_0_0j3
  · exact n1718_0_0j4
  · exact n1718_0_0j5
  · exact n1718_0_0j6
  · exact n1718_0_0j7
  · exact n1718_0_0j8
  · exact n1718_0_0j9
  · exact n1718_0_0j10
private theorem n1719_0_0j0 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t0
private theorem n1719_0_0j1 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t1
private theorem n1719_0_0j2 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t2
private theorem n1719_0_0j3 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t3
private theorem n1719_0_0j5 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t5
private theorem n1719_0_0j6 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1719_0_0v (fun _ => activeSpan122) n1719_0_0t6
private theorem n1719_0_0j7 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t7
private theorem n1719_0_0j8 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t8
private theorem n1719_0_0j9 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1719_0_0v (by simp) n1719_0_0t9
private theorem n1719_0_0j4 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1719_valid endpointValue1720_valid endpointPass1719_4
private theorem n1719_0_0j10 : SpanFeatureComponent (atomOwner ⟨1719,by decide⟩) 122 (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1719_valid endpointValue1720_valid endpointPass1719_10
theorem atomReplay1719 : Numerics.SpanFeatureBounds (atomOwner ⟨1719,by decide⟩) (atomSpan ⟨1719,by decide⟩) (atomLeft ⟨1719,by decide⟩) (atomRight ⟨1719,by decide⟩) := by
  have hs : atomSpan ⟨1719,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1719,by decide⟩ = (⟨27823508927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1719,by decide⟩ = (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1719_0_0j0
  · exact n1719_0_0j1
  · exact n1719_0_0j2
  · exact n1719_0_0j3
  · exact n1719_0_0j4
  · exact n1719_0_0j5
  · exact n1719_0_0j6
  · exact n1719_0_0j7
  · exact n1719_0_0j8
  · exact n1719_0_0j9
  · exact n1719_0_0j10
private theorem n1720_0_0j0 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t0
private theorem n1720_0_0j1 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t1
private theorem n1720_0_0j2 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t2
private theorem n1720_0_0j3 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t3
private theorem n1720_0_0j5 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t5
private theorem n1720_0_0j6 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1720_0_0v (fun _ => activeSpan122) n1720_0_0t6
private theorem n1720_0_0j7 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t7
private theorem n1720_0_0j8 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t8
private theorem n1720_0_0j9 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1720_0_0v (by simp) n1720_0_0t9
private theorem n1720_0_0j4 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1720_valid endpointValue1721_valid endpointPass1720_4
private theorem n1720_0_0j10 : SpanFeatureComponent (atomOwner ⟨1720,by decide⟩) 122 (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) (⟨206104947,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1720_valid endpointValue1721_valid endpointPass1720_10
theorem atomReplay1720 : Numerics.SpanFeatureBounds (atomOwner ⟨1720,by decide⟩) (atomSpan ⟨1720,by decide⟩) (atomLeft ⟨1720,by decide⟩) (atomRight ⟨1720,by decide⟩) := by
  have hs : atomSpan ⟨1720,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1720,by decide⟩ = (⟨3477979871,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1720,by decide⟩ = (⟨206104947,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1720_0_0j0
  · exact n1720_0_0j1
  · exact n1720_0_0j2
  · exact n1720_0_0j3
  · exact n1720_0_0j4
  · exact n1720_0_0j5
  · exact n1720_0_0j6
  · exact n1720_0_0j7
  · exact n1720_0_0j8
  · exact n1720_0_0j9
  · exact n1720_0_0j10
private theorem n1721_0_0j0 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t0
private theorem n1721_0_0j1 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t1
private theorem n1721_0_0j2 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t2
private theorem n1721_0_0j3 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t3
private theorem n1721_0_0j5 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t5
private theorem n1721_0_0j6 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1721_0_0v (fun _ => activeSpan122) n1721_0_0t6
private theorem n1721_0_0j7 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t7
private theorem n1721_0_0j8 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t8
private theorem n1721_0_0j9 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1721_0_0v (by simp) n1721_0_0t9
private theorem n1721_0_0j4 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1721_valid endpointValue1722_valid endpointPass1721_4
private theorem n1721_0_0j10 : SpanFeatureComponent (atomOwner ⟨1721,by decide⟩) 122 (⟨206104947,335544320,by decide,by decide⟩ : ℚ) (⟨434757743,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1721_valid endpointValue1722_valid endpointPass1721_10
theorem atomReplay1721 : Numerics.SpanFeatureBounds (atomOwner ⟨1721,by decide⟩) (atomSpan ⟨1721,by decide⟩) (atomLeft ⟨1721,by decide⟩) (atomRight ⟨1721,by decide⟩) := by
  have hs : atomSpan ⟨1721,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1721,by decide⟩ = (⟨206104947,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1721,by decide⟩ = (⟨434757743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1721_0_0j0
  · exact n1721_0_0j1
  · exact n1721_0_0j2
  · exact n1721_0_0j3
  · exact n1721_0_0j4
  · exact n1721_0_0j5
  · exact n1721_0_0j6
  · exact n1721_0_0j7
  · exact n1721_0_0j8
  · exact n1721_0_0j9
  · exact n1721_0_0j10
private theorem n1722_0_0j0 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t0
private theorem n1722_0_0j1 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t1
private theorem n1722_0_0j2 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t2
private theorem n1722_0_0j3 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t3
private theorem n1722_0_0j5 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t5
private theorem n1722_0_0j6 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1722_0_0v (fun _ => activeSpan122) n1722_0_0t6
private theorem n1722_0_0j7 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t7
private theorem n1722_0_0j8 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t8
private theorem n1722_0_0j9 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1722_0_0v (by simp) n1722_0_0t9
private theorem n1722_0_0j4 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1722_valid endpointValue1723_valid endpointPass1722_4
private theorem n1722_0_0j10 : SpanFeatureComponent (atomOwner ⟨1722,by decide⟩) 122 (⟨434757743,707788800,by decide,by decide⟩ : ℚ) (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1722_valid endpointValue1723_valid endpointPass1722_10
theorem atomReplay1722 : Numerics.SpanFeatureBounds (atomOwner ⟨1722,by decide⟩) (atomSpan ⟨1722,by decide⟩) (atomLeft ⟨1722,by decide⟩) (atomRight ⟨1722,by decide⟩) := by
  have hs : atomSpan ⟨1722,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1722,by decide⟩ = (⟨434757743,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1722,by decide⟩ = (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1722_0_0j0
  · exact n1722_0_0j1
  · exact n1722_0_0j2
  · exact n1722_0_0j3
  · exact n1722_0_0j4
  · exact n1722_0_0j5
  · exact n1722_0_0j6
  · exact n1722_0_0j7
  · exact n1722_0_0j8
  · exact n1722_0_0j9
  · exact n1722_0_0j10
private theorem n1723_0_0j0 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t0
private theorem n1723_0_0j1 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t1
private theorem n1723_0_0j2 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t2
private theorem n1723_0_0j3 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t3
private theorem n1723_0_0j5 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t5
private theorem n1723_0_0j6 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1723_0_0v (fun _ => activeSpan122) n1723_0_0t6
private theorem n1723_0_0j7 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t7
private theorem n1723_0_0j8 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t8
private theorem n1723_0_0j9 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1723_0_0v (by simp) n1723_0_0t9
private theorem n1723_0_0j4 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1723_valid endpointValue1724_valid endpointPass1723_4
private theorem n1723_0_0j10 : SpanFeatureComponent (atomOwner ⟨1723,by decide⟩) 122 (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) (⟨128820127,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1723_valid endpointValue1724_valid endpointPass1723_10
theorem atomReplay1723 : Numerics.SpanFeatureBounds (atomOwner ⟨1723,by decide⟩) (atomSpan ⟨1723,by decide⟩) (atomLeft ⟨1723,by decide⟩) (atomRight ⟨1723,by decide⟩) := by
  have hs : atomSpan ⟨1723,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1723,by decide⟩ = (⟨27824822083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1723,by decide⟩ = (⟨128820127,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1723_0_0j0
  · exact n1723_0_0j1
  · exact n1723_0_0j2
  · exact n1723_0_0j3
  · exact n1723_0_0j4
  · exact n1723_0_0j5
  · exact n1723_0_0j6
  · exact n1723_0_0j7
  · exact n1723_0_0j8
  · exact n1723_0_0j9
  · exact n1723_0_0j10
private theorem n1724_0_0j0 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t0
private theorem n1724_0_0j1 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t1
private theorem n1724_0_0j2 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t2
private theorem n1724_0_0j3 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t3
private theorem n1724_0_0j5 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t5
private theorem n1724_0_0j6 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1724_0_0v (fun _ => activeSpan122) n1724_0_0t6
private theorem n1724_0_0j7 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t7
private theorem n1724_0_0j8 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t8
private theorem n1724_0_0j9 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1724_0_0v (by simp) n1724_0_0t9
private theorem n1724_0_0j4 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1724_valid endpointValue1725_valid endpointPass1724_4
private theorem n1724_0_0j10 : SpanFeatureComponent (atomOwner ⟨1724,by decide⟩) 122 (⟨128820127,209715200,by decide,by decide⟩ : ℚ) (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1724_valid endpointValue1725_valid endpointPass1724_10
theorem atomReplay1724 : Numerics.SpanFeatureBounds (atomOwner ⟨1724,by decide⟩) (atomSpan ⟨1724,by decide⟩) (atomLeft ⟨1724,by decide⟩) (atomRight ⟨1724,by decide⟩) := by
  have hs : atomSpan ⟨1724,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1724,by decide⟩ = (⟨128820127,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1724,by decide⟩ = (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1724_0_0j0
  · exact n1724_0_0j1
  · exact n1724_0_0j2
  · exact n1724_0_0j3
  · exact n1724_0_0j4
  · exact n1724_0_0j5
  · exact n1724_0_0j6
  · exact n1724_0_0j7
  · exact n1724_0_0j8
  · exact n1724_0_0j9
  · exact n1724_0_0j10
private theorem n1725_0_0j0 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t0
private theorem n1725_0_0j1 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t1
private theorem n1725_0_0j2 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t2
private theorem n1725_0_0j3 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t3
private theorem n1725_0_0j5 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t5
private theorem n1725_0_0j6 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1725_0_0v (fun _ => activeSpan122) n1725_0_0t6
private theorem n1725_0_0j7 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t7
private theorem n1725_0_0j8 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t8
private theorem n1725_0_0j9 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1725_0_0v (by simp) n1725_0_0t9
private theorem n1725_0_0j4 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1725_valid endpointValue1726_valid endpointPass1725_4
private theorem n1725_0_0j10 : SpanFeatureComponent (atomOwner ⟨1725,by decide⟩) 122 (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) (⟨10869451,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1725_valid endpointValue1726_valid endpointPass1725_10
theorem atomReplay1725 : Numerics.SpanFeatureBounds (atomOwner ⟨1725,by decide⟩) (atomSpan ⟨1725,by decide⟩) (atomLeft ⟨1725,by decide⟩) (atomRight ⟨1725,by decide⟩) := by
  have hs : atomSpan ⟨1725,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1725,by decide⟩ = (⟨27825471593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1725,by decide⟩ = (⟨10869451,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1725_0_0j0
  · exact n1725_0_0j1
  · exact n1725_0_0j2
  · exact n1725_0_0j3
  · exact n1725_0_0j4
  · exact n1725_0_0j5
  · exact n1725_0_0j6
  · exact n1725_0_0j7
  · exact n1725_0_0j8
  · exact n1725_0_0j9
  · exact n1725_0_0j10
private theorem n1726_0_0j0 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t0
private theorem n1726_0_0j1 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t1
private theorem n1726_0_0j2 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t2
private theorem n1726_0_0j3 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t3
private theorem n1726_0_0j5 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t5
private theorem n1726_0_0j6 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1726_0_0v (fun _ => activeSpan122) n1726_0_0t6
private theorem n1726_0_0j7 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t7
private theorem n1726_0_0j8 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t8
private theorem n1726_0_0j9 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1726_0_0v (by simp) n1726_0_0t9
private theorem n1726_0_0j4 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1726_valid endpointValue1727_valid endpointPass1726_4
private theorem n1726_0_0j10 : SpanFeatureComponent (atomOwner ⟨1726,by decide⟩) 122 (⟨10869451,17694720,by decide,by decide⟩ : ℚ) (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1726_valid endpointValue1727_valid endpointPass1726_10
theorem atomReplay1726 : Numerics.SpanFeatureBounds (atomOwner ⟨1726,by decide⟩) (atomSpan ⟨1726,by decide⟩) (atomLeft ⟨1726,by decide⟩) (atomRight ⟨1726,by decide⟩) := by
  have hs : atomSpan ⟨1726,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1726,by decide⟩ = (⟨10869451,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1726,by decide⟩ = (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1726_0_0j0
  · exact n1726_0_0j1
  · exact n1726_0_0j2
  · exact n1726_0_0j3
  · exact n1726_0_0j4
  · exact n1726_0_0j5
  · exact n1726_0_0j6
  · exact n1726_0_0j7
  · exact n1726_0_0j8
  · exact n1726_0_0j9
  · exact n1726_0_0j10
private theorem n1727_0_0j0 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t0
private theorem n1727_0_0j1 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t1
private theorem n1727_0_0j2 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t2
private theorem n1727_0_0j3 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t3
private theorem n1727_0_0j5 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t5
private theorem n1727_0_0j6 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1727_0_0v (fun _ => activeSpan122) n1727_0_0t6
private theorem n1727_0_0j7 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t7
private theorem n1727_0_0j8 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t8
private theorem n1727_0_0j9 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1727_0_0v (by simp) n1727_0_0t9
private theorem n1727_0_0j4 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1727_valid endpointValue1728_valid endpointPass1727_4
private theorem n1727_0_0j10 : SpanFeatureComponent (atomOwner ⟨1727,by decide⟩) 122 (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1727_valid endpointValue1728_valid endpointPass1727_10
theorem atomReplay1727 : Numerics.SpanFeatureBounds (atomOwner ⟨1727,by decide⟩) (atomSpan ⟨1727,by decide⟩) (atomLeft ⟨1727,by decide⟩) (atomRight ⟨1727,by decide⟩) := by
  have hs : atomSpan ⟨1727,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1727,by decide⟩ = (⟨1030596901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1727,by decide⟩ = (⟨3478304611,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1727_0_0j0
  · exact n1727_0_0j1
  · exact n1727_0_0j2
  · exact n1727_0_0j3
  · exact n1727_0_0j4
  · exact n1727_0_0j5
  · exact n1727_0_0j6
  · exact n1727_0_0j7
  · exact n1727_0_0j8
  · exact n1727_0_0j9
  · exact n1727_0_0j10

theorem replayPart53 : CoversIndices AtomReplayed 1696 1728 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1696 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1696
  · intro h
    exact atomReplay1697
  · intro h
    exact atomReplay1698
  · intro h
    exact atomReplay1699
  · intro h
    exact atomReplay1700
  · intro h
    exact atomReplay1701
  · intro h
    exact atomReplay1702
  · intro h
    exact atomReplay1703
  · intro h
    exact atomReplay1704
  · intro h
    exact atomReplay1705
  · intro h
    exact atomReplay1706
  · intro h
    exact atomReplay1707
  · intro h
    exact atomReplay1708
  · intro h
    exact atomReplay1709
  · intro h
    exact atomReplay1710
  · intro h
    exact atomReplay1711
  · intro h
    exact atomReplay1712
  · intro h
    exact atomReplay1713
  · intro h
    exact atomReplay1714
  · intro h
    exact atomReplay1715
  · intro h
    exact atomReplay1716
  · intro h
    exact atomReplay1717
  · intro h
    exact atomReplay1718
  · intro h
    exact atomReplay1719
  · intro h
    exact atomReplay1720
  · intro h
    exact atomReplay1721
  · intro h
    exact atomReplay1722
  · intro h
    exact atomReplay1723
  · intro h
    exact atomReplay1724
  · intro h
    exact atomReplay1725
  · intro h
    exact atomReplay1726
  · intro h
    exact atomReplay1727
end Frankl.CertificateFeature
