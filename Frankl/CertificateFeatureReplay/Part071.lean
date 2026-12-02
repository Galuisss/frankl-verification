import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part071
import Frankl.CertificateFeatureReplay.Part069
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2272_0_0j0 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t0
private theorem n2272_0_0j1 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t1
private theorem n2272_0_0j2 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t2
private theorem n2272_0_0j3 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t3
private theorem n2272_0_0j5 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t5
private theorem n2272_0_0j6 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2272_0_0v (fun _ => activeSpan123) n2272_0_0t6
private theorem n2272_0_0j7 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t7
private theorem n2272_0_0j8 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t8
private theorem n2272_0_0j9 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2272_0_0v (by simp) n2272_0_0t9
private theorem n2272_0_0j4 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2272_valid endpointValue2273_valid endpointPass2272_4
private theorem n2272_0_0j10 : SpanFeatureComponent (atomOwner ⟨2272,by decide⟩) 123 (⟨16202627,26214400,by decide,by decide⟩ : ℚ) (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2272_valid endpointValue2273_valid endpointPass2272_10
theorem atomReplay2272 : Numerics.SpanFeatureBounds (atomOwner ⟨2272,by decide⟩) (atomSpan ⟨2272,by decide⟩) (atomLeft ⟨2272,by decide⟩) (atomRight ⟨2272,by decide⟩) := by
  have hs : atomSpan ⟨2272,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2272,by decide⟩ = (⟨16202627,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2272,by decide⟩ = (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2272_0_0j0
  · exact n2272_0_0j1
  · exact n2272_0_0j2
  · exact n2272_0_0j3
  · exact n2272_0_0j4
  · exact n2272_0_0j5
  · exact n2272_0_0j6
  · exact n2272_0_0j7
  · exact n2272_0_0j8
  · exact n2272_0_0j9
  · exact n2272_0_0j10
private theorem n2273_0_0j0 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t0
private theorem n2273_0_0j1 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t1
private theorem n2273_0_0j2 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t2
private theorem n2273_0_0j3 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t3
private theorem n2273_0_0j5 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t5
private theorem n2273_0_0j6 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2273_0_0v (fun _ => activeSpan123) n2273_0_0t6
private theorem n2273_0_0j7 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t7
private theorem n2273_0_0j8 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t8
private theorem n2273_0_0j9 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2273_0_0v (by simp) n2273_0_0t9
private theorem n2273_0_0j4 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2273_valid endpointValue2274_valid endpointPass2273_4
private theorem n2273_0_0j10 : SpanFeatureComponent (atomOwner ⟨2273,by decide⟩) 123 (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2273_valid endpointValue2274_valid endpointPass2273_10
theorem atomReplay2273 : Numerics.SpanFeatureBounds (atomOwner ⟨2273,by decide⟩) (atomSpan ⟨2273,by decide⟩) (atomLeft ⟨2273,by decide⟩) (atomRight ⟨2273,by decide⟩) := by
  have hs : atomSpan ⟨2273,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2273,by decide⟩ = (⟨27998570843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2273,by decide⟩ = (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2273_0_0j0
  · exact n2273_0_0j1
  · exact n2273_0_0j2
  · exact n2273_0_0j3
  · exact n2273_0_0j4
  · exact n2273_0_0j5
  · exact n2273_0_0j6
  · exact n2273_0_0j7
  · exact n2273_0_0j8
  · exact n2273_0_0j9
  · exact n2273_0_0j10
private theorem n2274_0_0j0 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t0
private theorem n2274_0_0j1 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t1
private theorem n2274_0_0j2 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t2
private theorem n2274_0_0j3 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t3
private theorem n2274_0_0j5 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t5
private theorem n2274_0_0j6 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2274_0_0v (fun _ => activeSpan123) n2274_0_0t6
private theorem n2274_0_0j7 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t7
private theorem n2274_0_0j8 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t8
private theorem n2274_0_0j9 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2274_0_0v (by simp) n2274_0_0t9
private theorem n2274_0_0j4 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2274_valid endpointValue2275_valid endpointPass2274_4
private theorem n2274_0_0j10 : SpanFeatureComponent (atomOwner ⟨2274,by decide⟩) 123 (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2274_valid endpointValue2275_valid endpointPass2274_10
theorem atomReplay2274 : Numerics.SpanFeatureBounds (atomOwner ⟨2274,by decide⟩) (atomSpan ⟨2274,by decide⟩) (atomLeft ⟨2274,by decide⟩) (atomRight ⟨2274,by decide⟩) := by
  have hs : atomSpan ⟨2274,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2274,by decide⟩ = (⟨3499875233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2274,by decide⟩ = (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2274_0_0j0
  · exact n2274_0_0j1
  · exact n2274_0_0j2
  · exact n2274_0_0j3
  · exact n2274_0_0j4
  · exact n2274_0_0j5
  · exact n2274_0_0j6
  · exact n2274_0_0j7
  · exact n2274_0_0j8
  · exact n2274_0_0j9
  · exact n2274_0_0j10
private theorem n2275_0_0j0 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t0
private theorem n2275_0_0j1 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t1
private theorem n2275_0_0j2 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t2
private theorem n2275_0_0j3 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t3
private theorem n2275_0_0j5 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t5
private theorem n2275_0_0j6 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2275_0_0v (fun _ => activeSpan123) n2275_0_0t6
private theorem n2275_0_0j7 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t7
private theorem n2275_0_0j8 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t8
private theorem n2275_0_0j9 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2275_0_0v (by simp) n2275_0_0t9
private theorem n2275_0_0j4 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2275_valid endpointValue2276_valid endpointPass2275_4
private theorem n2275_0_0j10 : SpanFeatureComponent (atomOwner ⟨2275,by decide⟩) 123 (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) (⟨106811,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2275_valid endpointValue2276_valid endpointPass2275_10
theorem atomReplay2275 : Numerics.SpanFeatureBounds (atomOwner ⟨2275,by decide⟩) (atomSpan ⟨2275,by decide⟩) (atomLeft ⟨2275,by decide⟩) (atomRight ⟨2275,by decide⟩) := by
  have hs : atomSpan ⟨2275,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2275,by decide⟩ = (⟨1037016019,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2275,by decide⟩ = (⟨106811,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2275_0_0j0
  · exact n2275_0_0j1
  · exact n2275_0_0j2
  · exact n2275_0_0j3
  · exact n2275_0_0j4
  · exact n2275_0_0j5
  · exact n2275_0_0j6
  · exact n2275_0_0j7
  · exact n2275_0_0j8
  · exact n2275_0_0j9
  · exact n2275_0_0j10
private theorem n2276_0_0j0 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t0
private theorem n2276_0_0j1 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t1
private theorem n2276_0_0j2 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t2
private theorem n2276_0_0j3 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t3
private theorem n2276_0_0j5 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t5
private theorem n2276_0_0j6 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2276_0_0v (fun _ => activeSpan123) n2276_0_0t6
private theorem n2276_0_0j7 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t7
private theorem n2276_0_0j8 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t8
private theorem n2276_0_0j9 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2276_0_0v (by simp) n2276_0_0t9
private theorem n2276_0_0j4 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2276_valid endpointValue2277_valid endpointPass2276_4
private theorem n2276_0_0j10 : SpanFeatureComponent (atomOwner ⟨2276,by decide⟩) 123 (⟨106811,172800,by decide,by decide⟩ : ℚ) (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2276_valid endpointValue2277_valid endpointPass2276_10
theorem atomReplay2276 : Numerics.SpanFeatureBounds (atomOwner ⟨2276,by decide⟩) (atomSpan ⟨2276,by decide⟩) (atomLeft ⟨2276,by decide⟩) (atomRight ⟨2276,by decide⟩) := by
  have hs : atomSpan ⟨2276,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2276,by decide⟩ = (⟨106811,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2276,by decide⟩ = (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2276_0_0j0
  · exact n2276_0_0j1
  · exact n2276_0_0j2
  · exact n2276_0_0j3
  · exact n2276_0_0j4
  · exact n2276_0_0j5
  · exact n2276_0_0j6
  · exact n2276_0_0j7
  · exact n2276_0_0j8
  · exact n2276_0_0j9
  · exact n2276_0_0j10
private theorem n2277_0_0j0 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t0
private theorem n2277_0_0j1 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t1
private theorem n2277_0_0j2 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t2
private theorem n2277_0_0j3 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t3
private theorem n2277_0_0j5 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t5
private theorem n2277_0_0j6 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2277_0_0v (fun _ => activeSpan123) n2277_0_0t6
private theorem n2277_0_0j7 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t7
private theorem n2277_0_0j8 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t8
private theorem n2277_0_0j9 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2277_0_0v (by simp) n2277_0_0t9
private theorem n2277_0_0j4 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2277_valid endpointValue2278_valid endpointPass2277_4
private theorem n2277_0_0j10 : SpanFeatureComponent (atomOwner ⟨2277,by decide⟩) 123 (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) (⟨129632973,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2277_valid endpointValue2278_valid endpointPass2277_10
theorem atomReplay2277 : Numerics.SpanFeatureBounds (atomOwner ⟨2277,by decide⟩) (atomSpan ⟨2277,by decide⟩) (atomLeft ⟨2277,by decide⟩) (atomRight ⟨2277,by decide⟩) := by
  have hs : atomSpan ⟨2277,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2277,by decide⟩ = (⟨28000292671,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2277,by decide⟩ = (⟨129632973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2277_0_0j0
  · exact n2277_0_0j1
  · exact n2277_0_0j2
  · exact n2277_0_0j3
  · exact n2277_0_0j4
  · exact n2277_0_0j5
  · exact n2277_0_0j6
  · exact n2277_0_0j7
  · exact n2277_0_0j8
  · exact n2277_0_0j9
  · exact n2277_0_0j10
private theorem n2278_0_0j0 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t0
private theorem n2278_0_0j1 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t1
private theorem n2278_0_0j2 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t2
private theorem n2278_0_0j3 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t3
private theorem n2278_0_0j5 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t5
private theorem n2278_0_0j6 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2278_0_0v (fun _ => activeSpan123) n2278_0_0t6
private theorem n2278_0_0j7 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t7
private theorem n2278_0_0j8 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t8
private theorem n2278_0_0j9 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2278_0_0v (by simp) n2278_0_0t9
private theorem n2278_0_0j4 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2278_valid endpointValue2279_valid endpointPass2278_4
private theorem n2278_0_0j10 : SpanFeatureComponent (atomOwner ⟨2278,by decide⟩) 123 (⟨129632973,209715200,by decide,by decide⟩ : ℚ) (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2278_valid endpointValue2279_valid endpointPass2278_10
theorem atomReplay2278 : Numerics.SpanFeatureBounds (atomOwner ⟨2278,by decide⟩) (atomSpan ⟨2278,by decide⟩) (atomLeft ⟨2278,by decide⟩) (atomRight ⟨2278,by decide⟩) := by
  have hs : atomSpan ⟨2278,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2278,by decide⟩ = (⟨129632973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2278,by decide⟩ = (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2278_0_0j0
  · exact n2278_0_0j1
  · exact n2278_0_0j2
  · exact n2278_0_0j3
  · exact n2278_0_0j4
  · exact n2278_0_0j5
  · exact n2278_0_0j6
  · exact n2278_0_0j7
  · exact n2278_0_0j8
  · exact n2278_0_0j9
  · exact n2278_0_0j10
private theorem n2279_0_0j0 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t0
private theorem n2279_0_0j1 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t1
private theorem n2279_0_0j2 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t2
private theorem n2279_0_0j3 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t3
private theorem n2279_0_0j5 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t5
private theorem n2279_0_0j6 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2279_0_0v (fun _ => activeSpan123) n2279_0_0t6
private theorem n2279_0_0j7 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t7
private theorem n2279_0_0j8 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t8
private theorem n2279_0_0j9 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2279_0_0v (by simp) n2279_0_0t9
private theorem n2279_0_0j4 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2279_valid endpointValue2280_valid endpointPass2279_4
private theorem n2279_0_0j10 : SpanFeatureComponent (atomOwner ⟨2279,by decide⟩) 123 (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) (⟨437524687,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2279_valid endpointValue2280_valid endpointPass2279_10
theorem atomReplay2279 : Numerics.SpanFeatureBounds (atomOwner ⟨2279,by decide⟩) (atomSpan ⟨2279,by decide⟩) (atomLeft ⟨2279,by decide⟩) (atomRight ⟨2279,by decide⟩) := by
  have hs : atomSpan ⟨2279,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2279,by decide⟩ = (⟨28001151269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2279,by decide⟩ = (⟨437524687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2279_0_0j0
  · exact n2279_0_0j1
  · exact n2279_0_0j2
  · exact n2279_0_0j3
  · exact n2279_0_0j4
  · exact n2279_0_0j5
  · exact n2279_0_0j6
  · exact n2279_0_0j7
  · exact n2279_0_0j8
  · exact n2279_0_0j9
  · exact n2279_0_0j10
private theorem n2280_0_0j0 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t0
private theorem n2280_0_0j1 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t1
private theorem n2280_0_0j2 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t2
private theorem n2280_0_0j3 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t3
private theorem n2280_0_0j5 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t5
private theorem n2280_0_0j6 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2280_0_0v (fun _ => activeSpan123) n2280_0_0t6
private theorem n2280_0_0j7 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t7
private theorem n2280_0_0j8 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t8
private theorem n2280_0_0j9 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2280_0_0v (by simp) n2280_0_0t9
private theorem n2280_0_0j4 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2280_valid endpointValue2281_valid endpointPass2280_4
private theorem n2280_0_0j10 : SpanFeatureComponent (atomOwner ⟨2280,by decide⟩) 123 (⟨437524687,707788800,by decide,by decide⟩ : ℚ) (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2280_valid endpointValue2281_valid endpointPass2280_10
theorem atomReplay2280 : Numerics.SpanFeatureBounds (atomOwner ⟨2280,by decide⟩) (atomSpan ⟨2280,by decide⟩) (atomLeft ⟨2280,by decide⟩) (atomRight ⟨2280,by decide⟩) := by
  have hs : atomSpan ⟨2280,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2280,by decide⟩ = (⟨437524687,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2280,by decide⟩ = (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2280_0_0j0
  · exact n2280_0_0j1
  · exact n2280_0_0j2
  · exact n2280_0_0j3
  · exact n2280_0_0j4
  · exact n2280_0_0j5
  · exact n2280_0_0j6
  · exact n2280_0_0j7
  · exact n2280_0_0j8
  · exact n2280_0_0j9
  · exact n2280_0_0j10
private theorem n2281_0_0j0 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t0
private theorem n2281_0_0j1 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t1
private theorem n2281_0_0j2 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t2
private theorem n2281_0_0j3 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t3
private theorem n2281_0_0j5 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t5
private theorem n2281_0_0j6 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2281_0_0v (fun _ => activeSpan123) n2281_0_0t6
private theorem n2281_0_0j7 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t7
private theorem n2281_0_0j8 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t8
private theorem n2281_0_0j9 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2281_0_0v (by simp) n2281_0_0t9
private theorem n2281_0_0j4 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2281_valid endpointValue2282_valid endpointPass2281_4
private theorem n2281_0_0j10 : SpanFeatureComponent (atomOwner ⟨2281,by decide⟩) 123 (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2281_valid endpointValue2282_valid endpointPass2281_10
theorem atomReplay2281 : Numerics.SpanFeatureBounds (atomOwner ⟨2281,by decide⟩) (atomSpan ⟨2281,by decide⟩) (atomLeft ⟨2281,by decide⟩) (atomRight ⟨2281,by decide⟩) := by
  have hs : atomSpan ⟨2281,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2281,by decide⟩ = (⟨1037111417,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2281,by decide⟩ = (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2281_0_0j0
  · exact n2281_0_0j1
  · exact n2281_0_0j2
  · exact n2281_0_0j3
  · exact n2281_0_0j4
  · exact n2281_0_0j5
  · exact n2281_0_0j6
  · exact n2281_0_0j7
  · exact n2281_0_0j8
  · exact n2281_0_0j9
  · exact n2281_0_0j10
private theorem n2282_0_0j0 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t0
private theorem n2282_0_0j1 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t1
private theorem n2282_0_0j2 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t2
private theorem n2282_0_0j3 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t3
private theorem n2282_0_0j5 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t5
private theorem n2282_0_0j6 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2282_0_0v (fun _ => activeSpan123) n2282_0_0t6
private theorem n2282_0_0j7 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t7
private theorem n2282_0_0j8 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t8
private theorem n2282_0_0j9 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2282_0_0v (by simp) n2282_0_0t9
private theorem n2282_0_0j4 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2282_valid endpointValue2283_valid endpointPass2282_4
private theorem n2282_0_0j10 : SpanFeatureComponent (atomOwner ⟨2282,by decide⟩) 123 (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2282_valid endpointValue2283_valid endpointPass2282_10
theorem atomReplay2282 : Numerics.SpanFeatureBounds (atomOwner ⟨2282,by decide⟩) (atomSpan ⟨2282,by decide⟩) (atomLeft ⟨2282,by decide⟩) (atomRight ⟨2282,by decide⟩) := by
  have hs : atomSpan ⟨2282,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2282,by decide⟩ = (⟨3500304517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2282,by decide⟩ = (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2282_0_0j0
  · exact n2282_0_0j1
  · exact n2282_0_0j2
  · exact n2282_0_0j3
  · exact n2282_0_0j4
  · exact n2282_0_0j5
  · exact n2282_0_0j6
  · exact n2282_0_0j7
  · exact n2282_0_0j8
  · exact n2282_0_0j9
  · exact n2282_0_0j10
private theorem n2283_0_0j0 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t0
private theorem n2283_0_0j1 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t1
private theorem n2283_0_0j2 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t2
private theorem n2283_0_0j3 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t3
private theorem n2283_0_0j5 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t5
private theorem n2283_0_0j6 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2283_0_0v (fun _ => activeSpan123) n2283_0_0t6
private theorem n2283_0_0j7 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t7
private theorem n2283_0_0j8 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t8
private theorem n2283_0_0j9 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2283_0_0v (by simp) n2283_0_0t9
private theorem n2283_0_0j4 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2283_valid endpointValue2284_valid endpointPass2283_4
private theorem n2283_0_0j10 : SpanFeatureComponent (atomOwner ⟨2283,by decide⟩) 123 (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) (⟨2025701,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2283_valid endpointValue2284_valid endpointPass2283_10
theorem atomReplay2283 : Numerics.SpanFeatureBounds (atomOwner ⟨2283,by decide⟩) (atomSpan ⟨2283,by decide⟩) (atomLeft ⟨2283,by decide⟩) (atomRight ⟨2283,by decide⟩) := by
  have hs : atomSpan ⟨2283,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2283,by decide⟩ = (⟨28002863593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2283,by decide⟩ = (⟨2025701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2283_0_0j0
  · exact n2283_0_0j1
  · exact n2283_0_0j2
  · exact n2283_0_0j3
  · exact n2283_0_0j4
  · exact n2283_0_0j5
  · exact n2283_0_0j6
  · exact n2283_0_0j7
  · exact n2283_0_0j8
  · exact n2283_0_0j9
  · exact n2283_0_0j10
private theorem n2284_0_0j0 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t0
private theorem n2284_0_0j1 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t1
private theorem n2284_0_0j2 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t2
private theorem n2284_0_0j3 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t3
private theorem n2284_0_0j5 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t5
private theorem n2284_0_0j6 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2284_0_0v (fun _ => activeSpan123) n2284_0_0t6
private theorem n2284_0_0j7 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t7
private theorem n2284_0_0j8 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t8
private theorem n2284_0_0j9 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2284_0_0v (by simp) n2284_0_0t9
private theorem n2284_0_0j4 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2284_valid endpointValue2285_valid endpointPass2284_4
private theorem n2284_0_0j10 : SpanFeatureComponent (atomOwner ⟨2284,by decide⟩) 123 (⟨2025701,3276800,by decide,by decide⟩ : ℚ) (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2284_valid endpointValue2285_valid endpointPass2284_10
theorem atomReplay2284 : Numerics.SpanFeatureBounds (atomOwner ⟨2284,by decide⟩) (atomSpan ⟨2284,by decide⟩) (atomLeft ⟨2284,by decide⟩) (atomRight ⟨2284,by decide⟩) := by
  have hs : atomSpan ⟨2284,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2284,by decide⟩ = (⟨2025701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2284,by decide⟩ = (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2284_0_0j0
  · exact n2284_0_0j1
  · exact n2284_0_0j2
  · exact n2284_0_0j3
  · exact n2284_0_0j4
  · exact n2284_0_0j5
  · exact n2284_0_0j6
  · exact n2284_0_0j7
  · exact n2284_0_0j8
  · exact n2284_0_0j9
  · exact n2284_0_0j10
private theorem n2285_0_0j0 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t0
private theorem n2285_0_0j1 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t1
private theorem n2285_0_0j2 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t2
private theorem n2285_0_0j3 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t3
private theorem n2285_0_0j5 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t5
private theorem n2285_0_0j6 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2285_0_0v (fun _ => activeSpan123) n2285_0_0t6
private theorem n2285_0_0j7 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t7
private theorem n2285_0_0j8 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t8
private theorem n2285_0_0j9 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2285_0_0v (by simp) n2285_0_0t9
private theorem n2285_0_0j4 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2285_valid endpointValue2286_valid endpointPass2285_4
private theorem n2285_0_0j10 : SpanFeatureComponent (atomOwner ⟨2285,by decide⟩) 123 (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2285_valid endpointValue2286_valid endpointPass2285_10
theorem atomReplay2285 : Numerics.SpanFeatureBounds (atomOwner ⟨2285,by decide⟩) (atomSpan ⟨2285,by decide⟩) (atomLeft ⟨2285,by decide⟩) (atomRight ⟨2285,by decide⟩) := by
  have hs : atomSpan ⟨2285,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2285,by decide⟩ = (⟨28003717223,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2285,by decide⟩ = (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2285_0_0j0
  · exact n2285_0_0j1
  · exact n2285_0_0j2
  · exact n2285_0_0j3
  · exact n2285_0_0j4
  · exact n2285_0_0j5
  · exact n2285_0_0j6
  · exact n2285_0_0j7
  · exact n2285_0_0j8
  · exact n2285_0_0j9
  · exact n2285_0_0j10
private theorem n2286_0_0j0 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t0
private theorem n2286_0_0j1 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t1
private theorem n2286_0_0j2 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t2
private theorem n2286_0_0j3 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t3
private theorem n2286_0_0j5 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t5
private theorem n2286_0_0j6 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2286_0_0v (fun _ => activeSpan123) n2286_0_0t6
private theorem n2286_0_0j7 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t7
private theorem n2286_0_0j8 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t8
private theorem n2286_0_0j9 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2286_0_0v (by simp) n2286_0_0t9
private theorem n2286_0_0j4 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2286_valid endpointValue2287_valid endpointPass2286_4
private theorem n2286_0_0j10 : SpanFeatureComponent (atomOwner ⟨2286,by decide⟩) 123 (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2286_valid endpointValue2287_valid endpointPass2286_10
theorem atomReplay2286 : Numerics.SpanFeatureBounds (atomOwner ⟨2286,by decide⟩) (atomSpan ⟨2286,by decide⟩) (atomLeft ⟨2286,by decide⟩) (atomRight ⟨2286,by decide⟩) := by
  have hs : atomSpan ⟨2286,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2286,by decide⟩ = (⟨3500517923,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2286,by decide⟩ = (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2286_0_0j0
  · exact n2286_0_0j1
  · exact n2286_0_0j2
  · exact n2286_0_0j3
  · exact n2286_0_0j4
  · exact n2286_0_0j5
  · exact n2286_0_0j6
  · exact n2286_0_0j7
  · exact n2286_0_0j8
  · exact n2286_0_0j9
  · exact n2286_0_0j10
private theorem n2287_0_0j0 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t0
private theorem n2287_0_0j1 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t1
private theorem n2287_0_0j2 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t2
private theorem n2287_0_0j3 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t3
private theorem n2287_0_0j5 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t5
private theorem n2287_0_0j6 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2287_0_0v (fun _ => activeSpan123) n2287_0_0t6
private theorem n2287_0_0j7 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t7
private theorem n2287_0_0j8 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t8
private theorem n2287_0_0j9 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2287_0_0v (by simp) n2287_0_0t9
private theorem n2287_0_0j4 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2287_valid endpointValue2288_valid endpointPass2287_4
private theorem n2287_0_0j10 : SpanFeatureComponent (atomOwner ⟨2287,by decide⟩) 123 (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) (⟨437578037,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2287_valid endpointValue2288_valid endpointPass2287_10
theorem atomReplay2287 : Numerics.SpanFeatureBounds (atomOwner ⟨2287,by decide⟩) (atomSpan ⟨2287,by decide⟩) (atomLeft ⟨2287,by decide⟩) (atomRight ⟨2287,by decide⟩) := by
  have hs : atomSpan ⟨2287,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2287,by decide⟩ = (⟨1037206263,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2287,by decide⟩ = (⟨437578037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2287_0_0j0
  · exact n2287_0_0j1
  · exact n2287_0_0j2
  · exact n2287_0_0j3
  · exact n2287_0_0j4
  · exact n2287_0_0j5
  · exact n2287_0_0j6
  · exact n2287_0_0j7
  · exact n2287_0_0j8
  · exact n2287_0_0j9
  · exact n2287_0_0j10
private theorem n2288_0_0j0 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t0
private theorem n2288_0_0j1 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t1
private theorem n2288_0_0j2 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t2
private theorem n2288_0_0j3 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t3
private theorem n2288_0_0j5 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t5
private theorem n2288_0_0j6 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2288_0_0v (fun _ => activeSpan123) n2288_0_0t6
private theorem n2288_0_0j7 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t7
private theorem n2288_0_0j8 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t8
private theorem n2288_0_0j9 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2288_0_0v (by simp) n2288_0_0t9
private theorem n2288_0_0j4 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2288_valid endpointValue2289_valid endpointPass2288_4
private theorem n2288_0_0j10 : SpanFeatureComponent (atomOwner ⟨2288,by decide⟩) 123 (⟨437578037,707788800,by decide,by decide⟩ : ℚ) (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2288_valid endpointValue2289_valid endpointPass2288_10
theorem atomReplay2288 : Numerics.SpanFeatureBounds (atomOwner ⟨2288,by decide⟩) (atomSpan ⟨2288,by decide⟩) (atomLeft ⟨2288,by decide⟩) (atomRight ⟨2288,by decide⟩) := by
  have hs : atomSpan ⟨2288,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2288,by decide⟩ = (⟨437578037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2288,by decide⟩ = (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2288_0_0j0
  · exact n2288_0_0j1
  · exact n2288_0_0j2
  · exact n2288_0_0j3
  · exact n2288_0_0j4
  · exact n2288_0_0j5
  · exact n2288_0_0j6
  · exact n2288_0_0j7
  · exact n2288_0_0j8
  · exact n2288_0_0j9
  · exact n2288_0_0j10
private theorem n2289_0_0j0 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t0
private theorem n2289_0_0j1 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t1
private theorem n2289_0_0j2 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t2
private theorem n2289_0_0j3 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t3
private theorem n2289_0_0j5 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t5
private theorem n2289_0_0j6 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2289_0_0v (fun _ => activeSpan123) n2289_0_0t6
private theorem n2289_0_0j7 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t7
private theorem n2289_0_0j8 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t8
private theorem n2289_0_0j9 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2289_0_0v (by simp) n2289_0_0t9
private theorem n2289_0_0j4 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2289_valid endpointValue2290_valid endpointPass2289_4
private theorem n2289_0_0j10 : SpanFeatureComponent (atomOwner ⟨2289,by decide⟩) 123 (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) (⟨129656683,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2289_valid endpointValue2290_valid endpointPass2289_10
theorem atomReplay2289 : Numerics.SpanFeatureBounds (atomOwner ⟨2289,by decide⟩) (atomSpan ⟨2289,by decide⟩) (atomLeft ⟨2289,by decide⟩) (atomRight ⟨2289,by decide⟩) := by
  have hs : atomSpan ⟨2289,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2289,by decide⟩ = (⟨28005419179,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2289,by decide⟩ = (⟨129656683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2289_0_0j0
  · exact n2289_0_0j1
  · exact n2289_0_0j2
  · exact n2289_0_0j3
  · exact n2289_0_0j4
  · exact n2289_0_0j5
  · exact n2289_0_0j6
  · exact n2289_0_0j7
  · exact n2289_0_0j8
  · exact n2289_0_0j9
  · exact n2289_0_0j10
private theorem n2290_0_0j0 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t0
private theorem n2290_0_0j1 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t1
private theorem n2290_0_0j2 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t2
private theorem n2290_0_0j3 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t3
private theorem n2290_0_0j5 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t5
private theorem n2290_0_0j6 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2290_0_0v (fun _ => activeSpan123) n2290_0_0t6
private theorem n2290_0_0j7 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t7
private theorem n2290_0_0j8 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t8
private theorem n2290_0_0j9 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2290_0_0v (by simp) n2290_0_0t9
private theorem n2290_0_0j4 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2290_valid endpointValue2291_valid endpointPass2290_4
private theorem n2290_0_0j10 : SpanFeatureComponent (atomOwner ⟨2290,by decide⟩) 123 (⟨129656683,209715200,by decide,by decide⟩ : ℚ) (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2290_valid endpointValue2291_valid endpointPass2290_10
theorem atomReplay2290 : Numerics.SpanFeatureBounds (atomOwner ⟨2290,by decide⟩) (atomSpan ⟨2290,by decide⟩) (atomLeft ⟨2290,by decide⟩) (atomRight ⟨2290,by decide⟩) := by
  have hs : atomSpan ⟨2290,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2290,by decide⟩ = (⟨129656683,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2290,by decide⟩ = (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2290_0_0j0
  · exact n2290_0_0j1
  · exact n2290_0_0j2
  · exact n2290_0_0j3
  · exact n2290_0_0j4
  · exact n2290_0_0j5
  · exact n2290_0_0j6
  · exact n2290_0_0j7
  · exact n2290_0_0j8
  · exact n2290_0_0j9
  · exact n2290_0_0j10
private theorem n2291_0_0j0 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t0
private theorem n2291_0_0j1 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t1
private theorem n2291_0_0j2 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t2
private theorem n2291_0_0j3 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t3
private theorem n2291_0_0j5 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t5
private theorem n2291_0_0j6 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2291_0_0v (fun _ => activeSpan123) n2291_0_0t6
private theorem n2291_0_0j7 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t7
private theorem n2291_0_0j8 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t8
private theorem n2291_0_0j9 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2291_0_0v (by simp) n2291_0_0t9
private theorem n2291_0_0j4 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2291_valid endpointValue2292_valid endpointPass2291_4
private theorem n2291_0_0j10 : SpanFeatureComponent (atomOwner ⟨2291,by decide⟩) 123 (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) (⟨6837571,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2291_valid endpointValue2292_valid endpointPass2291_10
theorem atomReplay2291 : Numerics.SpanFeatureBounds (atomOwner ⟨2291,by decide⟩) (atomSpan ⟨2291,by decide⟩) (atomLeft ⟨2291,by decide⟩) (atomRight ⟨2291,by decide⟩) := by
  have hs : atomSpan ⟨2291,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2291,by decide⟩ = (⟨28006267409,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2291,by decide⟩ = (⟨6837571,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2291_0_0j0
  · exact n2291_0_0j1
  · exact n2291_0_0j2
  · exact n2291_0_0j3
  · exact n2291_0_0j4
  · exact n2291_0_0j5
  · exact n2291_0_0j6
  · exact n2291_0_0j7
  · exact n2291_0_0j8
  · exact n2291_0_0j9
  · exact n2291_0_0j10
private theorem n2292_0_0j0 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t0
private theorem n2292_0_0j1 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t1
private theorem n2292_0_0j2 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t2
private theorem n2292_0_0j3 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t3
private theorem n2292_0_0j5 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t5
private theorem n2292_0_0j6 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2292_0_0v (fun _ => activeSpan123) n2292_0_0t6
private theorem n2292_0_0j7 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t7
private theorem n2292_0_0j8 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t8
private theorem n2292_0_0j9 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2292_0_0v (by simp) n2292_0_0t9
private theorem n2292_0_0j4 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2292_valid endpointValue2293_valid endpointPass2292_4
private theorem n2292_0_0j10 : SpanFeatureComponent (atomOwner ⟨2292,by decide⟩) 123 (⟨6837571,11059200,by decide,by decide⟩ : ℚ) (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2292_valid endpointValue2293_valid endpointPass2292_10
theorem atomReplay2292 : Numerics.SpanFeatureBounds (atomOwner ⟨2292,by decide⟩) (atomSpan ⟨2292,by decide⟩) (atomLeft ⟨2292,by decide⟩) (atomRight ⟨2292,by decide⟩) := by
  have hs : atomSpan ⟨2292,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2292,by decide⟩ = (⟨6837571,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2292,by decide⟩ = (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2292_0_0j0
  · exact n2292_0_0j1
  · exact n2292_0_0j2
  · exact n2292_0_0j3
  · exact n2292_0_0j4
  · exact n2292_0_0j5
  · exact n2292_0_0j6
  · exact n2292_0_0j7
  · exact n2292_0_0j8
  · exact n2292_0_0j9
  · exact n2292_0_0j10
private theorem n2293_0_0j0 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t0
private theorem n2293_0_0j1 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t1
private theorem n2293_0_0j2 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t2
private theorem n2293_0_0j3 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t3
private theorem n2293_0_0j5 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t5
private theorem n2293_0_0j6 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2293_0_0v (fun _ => activeSpan123) n2293_0_0t6
private theorem n2293_0_0j7 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t7
private theorem n2293_0_0j8 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t8
private theorem n2293_0_0j9 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2293_0_0v (by simp) n2293_0_0t9
private theorem n2293_0_0j4 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2293_valid endpointValue2294_valid endpointPass2293_4
private theorem n2293_0_0j10 : SpanFeatureComponent (atomOwner ⟨2293,by decide⟩) 123 (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2293_valid endpointValue2294_valid endpointPass2293_10
theorem atomReplay2293 : Numerics.SpanFeatureBounds (atomOwner ⟨2293,by decide⟩) (atomSpan ⟨2293,by decide⟩) (atomLeft ⟨2293,by decide⟩) (atomRight ⟨2293,by decide⟩) := by
  have hs : atomSpan ⟨2293,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2293,by decide⟩ = (⟨1037300509,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2293,by decide⟩ = (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2293_0_0j0
  · exact n2293_0_0j1
  · exact n2293_0_0j2
  · exact n2293_0_0j3
  · exact n2293_0_0j4
  · exact n2293_0_0j5
  · exact n2293_0_0j6
  · exact n2293_0_0j7
  · exact n2293_0_0j8
  · exact n2293_0_0j9
  · exact n2293_0_0j10
private theorem n2294_0_0j0 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t0
private theorem n2294_0_0j1 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t1
private theorem n2294_0_0j2 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t2
private theorem n2294_0_0j3 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t3
private theorem n2294_0_0j5 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t5
private theorem n2294_0_0j6 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2294_0_0v (fun _ => activeSpan123) n2294_0_0t6
private theorem n2294_0_0j7 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t7
private theorem n2294_0_0j8 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t8
private theorem n2294_0_0j9 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2294_0_0v (by simp) n2294_0_0t9
private theorem n2294_0_0j4 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2294_valid endpointValue2295_valid endpointPass2294_4
private theorem n2294_0_0j10 : SpanFeatureComponent (atomOwner ⟨2294,by decide⟩) 123 (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2294_valid endpointValue2295_valid endpointPass2294_10
theorem atomReplay2294 : Numerics.SpanFeatureBounds (atomOwner ⟨2294,by decide⟩) (atomSpan ⟨2294,by decide⟩) (atomLeft ⟨2294,by decide⟩) (atomRight ⟨2294,by decide⟩) := by
  have hs : atomSpan ⟨2294,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2294,by decide⟩ = (⟨3500942023,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2294,by decide⟩ = (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2294_0_0j0
  · exact n2294_0_0j1
  · exact n2294_0_0j2
  · exact n2294_0_0j3
  · exact n2294_0_0j4
  · exact n2294_0_0j5
  · exact n2294_0_0j6
  · exact n2294_0_0j7
  · exact n2294_0_0j8
  · exact n2294_0_0j9
  · exact n2294_0_0j10
private theorem n2295_0_0j0 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t0
private theorem n2295_0_0j1 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t1
private theorem n2295_0_0j2 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t2
private theorem n2295_0_0j3 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t3
private theorem n2295_0_0j5 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t5
private theorem n2295_0_0j6 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2295_0_0v (fun _ => activeSpan123) n2295_0_0t6
private theorem n2295_0_0j7 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t7
private theorem n2295_0_0j8 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t8
private theorem n2295_0_0j9 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2295_0_0v (by simp) n2295_0_0t9
private theorem n2295_0_0j4 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2295_valid endpointValue2296_valid endpointPass2295_4
private theorem n2295_0_0j10 : SpanFeatureComponent (atomOwner ⟨2295,by decide⟩) 123 (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) (⟨16208553,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2295_valid endpointValue2296_valid endpointPass2295_10
theorem atomReplay2295 : Numerics.SpanFeatureBounds (atomOwner ⟨2295,by decide⟩) (atomSpan ⟨2295,by decide⟩) (atomLeft ⟨2295,by decide⟩) (atomRight ⟨2295,by decide⟩) := by
  have hs : atomSpan ⟨2295,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2295,by decide⟩ = (⟨28007958133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2295,by decide⟩ = (⟨16208553,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2295_0_0j0
  · exact n2295_0_0j1
  · exact n2295_0_0j2
  · exact n2295_0_0j3
  · exact n2295_0_0j4
  · exact n2295_0_0j5
  · exact n2295_0_0j6
  · exact n2295_0_0j7
  · exact n2295_0_0j8
  · exact n2295_0_0j9
  · exact n2295_0_0j10
private theorem n2296_0_0j0 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t0
private theorem n2296_0_0j1 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t1
private theorem n2296_0_0j2 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t2
private theorem n2296_0_0j3 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t3
private theorem n2296_0_0j5 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t5
private theorem n2296_0_0j6 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2296_0_0v (fun _ => activeSpan123) n2296_0_0t6
private theorem n2296_0_0j7 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t7
private theorem n2296_0_0j8 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t8
private theorem n2296_0_0j9 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2296_0_0v (by simp) n2296_0_0t9
private theorem n2296_0_0j4 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2296_valid endpointValue2297_valid endpointPass2296_4
private theorem n2296_0_0j10 : SpanFeatureComponent (atomOwner ⟨2296,by decide⟩) 123 (⟨16208553,26214400,by decide,by decide⟩ : ℚ) (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2296_valid endpointValue2297_valid endpointPass2296_10
theorem atomReplay2296 : Numerics.SpanFeatureBounds (atomOwner ⟨2296,by decide⟩) (atomSpan ⟨2296,by decide⟩) (atomLeft ⟨2296,by decide⟩) (atomRight ⟨2296,by decide⟩) := by
  have hs : atomSpan ⟨2296,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2296,by decide⟩ = (⟨16208553,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2296,by decide⟩ = (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2296_0_0j0
  · exact n2296_0_0j1
  · exact n2296_0_0j2
  · exact n2296_0_0j3
  · exact n2296_0_0j4
  · exact n2296_0_0j5
  · exact n2296_0_0j6
  · exact n2296_0_0j7
  · exact n2296_0_0j8
  · exact n2296_0_0j9
  · exact n2296_0_0j10
private theorem n2297_0_0j0 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t0
private theorem n2297_0_0j1 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t1
private theorem n2297_0_0j2 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t2
private theorem n2297_0_0j3 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t3
private theorem n2297_0_0j5 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t5
private theorem n2297_0_0j6 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2297_0_0v (fun _ => activeSpan123) n2297_0_0t6
private theorem n2297_0_0j7 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t7
private theorem n2297_0_0j8 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t8
private theorem n2297_0_0j9 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2297_0_0v (by simp) n2297_0_0t9
private theorem n2297_0_0j4 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2297_valid endpointValue2298_valid endpointPass2297_4
private theorem n2297_0_0j10 : SpanFeatureComponent (atomOwner ⟨2297,by decide⟩) 123 (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2297_valid endpointValue2298_valid endpointPass2297_10
theorem atomReplay2297 : Numerics.SpanFeatureBounds (atomOwner ⟨2297,by decide⟩) (atomSpan ⟨2297,by decide⟩) (atomLeft ⟨2297,by decide⟩) (atomRight ⟨2297,by decide⟩) := by
  have hs : atomSpan ⟨2297,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2297,by decide⟩ = (⟨28008800531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2297,by decide⟩ = (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2297_0_0j0
  · exact n2297_0_0j1
  · exact n2297_0_0j2
  · exact n2297_0_0j3
  · exact n2297_0_0j4
  · exact n2297_0_0j5
  · exact n2297_0_0j6
  · exact n2297_0_0j7
  · exact n2297_0_0j8
  · exact n2297_0_0j9
  · exact n2297_0_0j10
private theorem n2298_0_0j0 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t0
private theorem n2298_0_0j1 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t1
private theorem n2298_0_0j2 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t2
private theorem n2298_0_0j3 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t3
private theorem n2298_0_0j5 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t5
private theorem n2298_0_0j6 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2298_0_0v (fun _ => activeSpan123) n2298_0_0t6
private theorem n2298_0_0j7 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t7
private theorem n2298_0_0j8 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t8
private theorem n2298_0_0j9 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2298_0_0v (by simp) n2298_0_0t9
private theorem n2298_0_0j4 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2298_valid endpointValue2299_valid endpointPass2298_4
private theorem n2298_0_0j10 : SpanFeatureComponent (atomOwner ⟨2298,by decide⟩) 123 (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2298_valid endpointValue2299_valid endpointPass2298_10
theorem atomReplay2298 : Numerics.SpanFeatureBounds (atomOwner ⟨2298,by decide⟩) (atomSpan ⟨2298,by decide⟩) (atomLeft ⟨2298,by decide⟩) (atomRight ⟨2298,by decide⟩) := by
  have hs : atomSpan ⟨2298,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2298,by decide⟩ = (⟨3501152621,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2298,by decide⟩ = (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2298_0_0j0
  · exact n2298_0_0j1
  · exact n2298_0_0j2
  · exact n2298_0_0j3
  · exact n2298_0_0j4
  · exact n2298_0_0j5
  · exact n2298_0_0j6
  · exact n2298_0_0j7
  · exact n2298_0_0j8
  · exact n2298_0_0j9
  · exact n2298_0_0j10
private theorem n2299_0_0j0 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t0
private theorem n2299_0_0j1 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t1
private theorem n2299_0_0j2 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t2
private theorem n2299_0_0j3 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t3
private theorem n2299_0_0j5 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t5
private theorem n2299_0_0j6 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2299_0_0v (fun _ => activeSpan123) n2299_0_0t6
private theorem n2299_0_0j7 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t7
private theorem n2299_0_0j8 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t8
private theorem n2299_0_0j9 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2299_0_0v (by simp) n2299_0_0t9
private theorem n2299_0_0j4 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2299_valid endpointValue2300_valid endpointPass2299_4
private theorem n2299_0_0j10 : SpanFeatureComponent (atomOwner ⟨2299,by decide⟩) 123 (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) (⟨54707149,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2299_valid endpointValue2300_valid endpointPass2299_10
theorem atomReplay2299 : Numerics.SpanFeatureBounds (atomOwner ⟨2299,by decide⟩) (atomSpan ⟨2299,by decide⟩) (atomLeft ⟨2299,by decide⟩) (atomRight ⟨2299,by decide⟩) := by
  have hs : atomSpan ⟨2299,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2299,by decide⟩ = (⟨1037394107,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2299,by decide⟩ = (⟨54707149,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2299_0_0j0
  · exact n2299_0_0j1
  · exact n2299_0_0j2
  · exact n2299_0_0j3
  · exact n2299_0_0j4
  · exact n2299_0_0j5
  · exact n2299_0_0j6
  · exact n2299_0_0j7
  · exact n2299_0_0j8
  · exact n2299_0_0j9
  · exact n2299_0_0j10
private theorem n2300_0_0j0 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t0
private theorem n2300_0_0j1 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t1
private theorem n2300_0_0j2 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t2
private theorem n2300_0_0j3 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t3
private theorem n2300_0_0j5 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t5
private theorem n2300_0_0j6 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2300_0_0v (fun _ => activeSpan123) n2300_0_0t6
private theorem n2300_0_0j7 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t7
private theorem n2300_0_0j8 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t8
private theorem n2300_0_0j9 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2300_0_0v (by simp) n2300_0_0t9
private theorem n2300_0_0j4 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2300_valid endpointValue2301_valid endpointPass2300_4
private theorem n2300_0_0j10 : SpanFeatureComponent (atomOwner ⟨2300,by decide⟩) 123 (⟨54707149,88473600,by decide,by decide⟩ : ℚ) (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2300_valid endpointValue2301_valid endpointPass2300_10
theorem atomReplay2300 : Numerics.SpanFeatureBounds (atomOwner ⟨2300,by decide⟩) (atomSpan ⟨2300,by decide⟩) (atomLeft ⟨2300,by decide⟩) (atomRight ⟨2300,by decide⟩) := by
  have hs : atomSpan ⟨2300,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2300,by decide⟩ = (⟨54707149,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2300,by decide⟩ = (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2300_0_0j0
  · exact n2300_0_0j1
  · exact n2300_0_0j2
  · exact n2300_0_0j3
  · exact n2300_0_0j4
  · exact n2300_0_0j5
  · exact n2300_0_0j6
  · exact n2300_0_0j7
  · exact n2300_0_0j8
  · exact n2300_0_0j9
  · exact n2300_0_0j10
private theorem n2301_0_0j0 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t0
private theorem n2301_0_0j1 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t1
private theorem n2301_0_0j2 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t2
private theorem n2301_0_0j3 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t3
private theorem n2301_0_0j5 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t5
private theorem n2301_0_0j6 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2301_0_0v (fun _ => activeSpan123) n2301_0_0t6
private theorem n2301_0_0j7 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t7
private theorem n2301_0_0j8 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t8
private theorem n2301_0_0j9 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2301_0_0v (by simp) n2301_0_0t9
private theorem n2301_0_0j4 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2301_valid endpointValue2302_valid endpointPass2301_4
private theorem n2301_0_0j10 : SpanFeatureComponent (atomOwner ⟨2301,by decide⟩) 123 (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) (⟨129680081,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2301_valid endpointValue2302_valid endpointPass2301_10
theorem atomReplay2301 : Numerics.SpanFeatureBounds (atomOwner ⟨2301,by decide⟩) (atomSpan ⟨2301,by decide⟩) (atomLeft ⟨2301,by decide⟩) (atomRight ⟨2301,by decide⟩) := by
  have hs : atomSpan ⟨2301,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2301,by decide⟩ = (⟨28010479159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2301,by decide⟩ = (⟨129680081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2301_0_0j0
  · exact n2301_0_0j1
  · exact n2301_0_0j2
  · exact n2301_0_0j3
  · exact n2301_0_0j4
  · exact n2301_0_0j5
  · exact n2301_0_0j6
  · exact n2301_0_0j7
  · exact n2301_0_0j8
  · exact n2301_0_0j9
  · exact n2301_0_0j10
private theorem n2302_0_0j0 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t0
private theorem n2302_0_0j1 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t1
private theorem n2302_0_0j2 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t2
private theorem n2302_0_0j3 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t3
private theorem n2302_0_0j5 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t5
private theorem n2302_0_0j6 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2302_0_0v (fun _ => activeSpan123) n2302_0_0t6
private theorem n2302_0_0j7 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t7
private theorem n2302_0_0j8 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t8
private theorem n2302_0_0j9 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2302_0_0v (by simp) n2302_0_0t9
private theorem n2302_0_0j4 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2302_valid endpointValue2303_valid endpointPass2302_4
private theorem n2302_0_0j10 : SpanFeatureComponent (atomOwner ⟨2302,by decide⟩) 123 (⟨129680081,209715200,by decide,by decide⟩ : ℚ) (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2302_valid endpointValue2303_valid endpointPass2302_10
theorem atomReplay2302 : Numerics.SpanFeatureBounds (atomOwner ⟨2302,by decide⟩) (atomSpan ⟨2302,by decide⟩) (atomLeft ⟨2302,by decide⟩) (atomRight ⟨2302,by decide⟩) := by
  have hs : atomSpan ⟨2302,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2302,by decide⟩ = (⟨129680081,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2302,by decide⟩ = (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2302_0_0j0
  · exact n2302_0_0j1
  · exact n2302_0_0j2
  · exact n2302_0_0j3
  · exact n2302_0_0j4
  · exact n2302_0_0j5
  · exact n2302_0_0j6
  · exact n2302_0_0j7
  · exact n2302_0_0j8
  · exact n2302_0_0j9
  · exact n2302_0_0j10
private theorem n2303_0_0j0 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t0
private theorem n2303_0_0j1 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t1
private theorem n2303_0_0j2 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t2
private theorem n2303_0_0j3 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t3
private theorem n2303_0_0j5 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t5
private theorem n2303_0_0j6 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2303_0_0v (fun _ => activeSpan123) n2303_0_0t6
private theorem n2303_0_0j7 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t7
private theorem n2303_0_0j8 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t8
private theorem n2303_0_0j9 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2303_0_0v (by simp) n2303_0_0t9
private theorem n2303_0_0j4 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2303_valid endpointValue2304_valid endpointPass2303_4
private theorem n2303_0_0j10 : SpanFeatureComponent (atomOwner ⟨2303,by decide⟩) 123 (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) (⟨437683321,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2303_valid endpointValue2304_valid endpointPass2303_10
theorem atomReplay2303 : Numerics.SpanFeatureBounds (atomOwner ⟨2303,by decide⟩) (atomSpan ⟨2303,by decide⟩) (atomLeft ⟨2303,by decide⟩) (atomRight ⟨2303,by decide⟩) := by
  have hs : atomSpan ⟨2303,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2303,by decide⟩ = (⟨28011315293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2303,by decide⟩ = (⟨437683321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2303_0_0j0
  · exact n2303_0_0j1
  · exact n2303_0_0j2
  · exact n2303_0_0j3
  · exact n2303_0_0j4
  · exact n2303_0_0j5
  · exact n2303_0_0j6
  · exact n2303_0_0j7
  · exact n2303_0_0j8
  · exact n2303_0_0j9
  · exact n2303_0_0j10

theorem replayPart71 : CoversIndices AtomReplayed 2272 2304 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2272 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2272
  · intro h
    exact atomReplay2273
  · intro h
    exact atomReplay2274
  · intro h
    exact atomReplay2275
  · intro h
    exact atomReplay2276
  · intro h
    exact atomReplay2277
  · intro h
    exact atomReplay2278
  · intro h
    exact atomReplay2279
  · intro h
    exact atomReplay2280
  · intro h
    exact atomReplay2281
  · intro h
    exact atomReplay2282
  · intro h
    exact atomReplay2283
  · intro h
    exact atomReplay2284
  · intro h
    exact atomReplay2285
  · intro h
    exact atomReplay2286
  · intro h
    exact atomReplay2287
  · intro h
    exact atomReplay2288
  · intro h
    exact atomReplay2289
  · intro h
    exact atomReplay2290
  · intro h
    exact atomReplay2291
  · intro h
    exact atomReplay2292
  · intro h
    exact atomReplay2293
  · intro h
    exact atomReplay2294
  · intro h
    exact atomReplay2295
  · intro h
    exact atomReplay2296
  · intro h
    exact atomReplay2297
  · intro h
    exact atomReplay2298
  · intro h
    exact atomReplay2299
  · intro h
    exact atomReplay2300
  · intro h
    exact atomReplay2301
  · intro h
    exact atomReplay2302
  · intro h
    exact atomReplay2303
end Frankl.CertificateFeature
