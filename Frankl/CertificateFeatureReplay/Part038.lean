import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part038
import Frankl.CertificateFeatureReplay.Part036
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1216_0_0j0 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t0
private theorem n1216_0_0j1 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t1
private theorem n1216_0_0j2 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t2
private theorem n1216_0_0j3 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t3
private theorem n1216_0_0j5 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t5
private theorem n1216_0_0j6 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1216_0_0v (fun _ => activeSpan113) n1216_0_0t6
private theorem n1216_0_0j7 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t7
private theorem n1216_0_0j8 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t8
private theorem n1216_0_0j9 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_0_0v (by simp) n1216_0_0t9
private theorem n1216_1_0j10 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨955556879,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_1_0v (by simp) n1216_1_0t10
private theorem n1216_1_1j10 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨955556879,1677721600,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1216_1_1v (by simp) n1216_1_1t10
private theorem n1216_0_0j10 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1216_1_0j10 n1216_1_1j10
private theorem n1216_0_0j4 : SpanFeatureComponent (atomOwner ⟨1216,by decide⟩) 113 (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) (⟨403129691,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1216_valid endpointValue1217_valid endpointPass1216_4
theorem atomReplay1216 : Numerics.SpanFeatureBounds (atomOwner ⟨1216,by decide⟩) (atomSpan ⟨1216,by decide⟩) (atomLeft ⟨1216,by decide⟩) (atomRight ⟨1216,by decide⟩) := by
  have hs : atomSpan ⟨1216,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1216,by decide⟩ = (⟨3224971223,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1216,by decide⟩ = (⟨403129691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1216_0_0j0
  · exact n1216_0_0j1
  · exact n1216_0_0j2
  · exact n1216_0_0j3
  · exact n1216_0_0j4
  · exact n1216_0_0j5
  · exact n1216_0_0j6
  · exact n1216_0_0j7
  · exact n1216_0_0j8
  · exact n1216_0_0j9
  · exact n1216_0_0j10
private theorem n1217_0_0j0 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t0
private theorem n1217_0_0j1 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t1
private theorem n1217_0_0j2 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t2
private theorem n1217_0_0j3 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t3
private theorem n1217_0_0j5 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t5
private theorem n1217_0_0j6 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1217_0_0v (fun _ => activeSpan113) n1217_0_0t6
private theorem n1217_0_0j7 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t7
private theorem n1217_0_0j8 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t8
private theorem n1217_0_0j9 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_0_0v (by simp) n1217_0_0t9
private theorem n1217_1_0j10 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨25800563251,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_1_0v (by simp) n1217_1_0t10
private theorem n1217_1_1j10 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨25800563251,45298483200,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1217_1_1v (by simp) n1217_1_1t10
private theorem n1217_0_0j10 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1217_1_0j10 n1217_1_1j10
private theorem n1217_0_0j4 : SpanFeatureComponent (atomOwner ⟨1217,by decide⟩) 113 (⟨403129691,707788800,by decide,by decide⟩ : ℚ) (⟨119448263,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1217_valid endpointValue1218_valid endpointPass1217_4
theorem atomReplay1217 : Numerics.SpanFeatureBounds (atomOwner ⟨1217,by decide⟩) (atomSpan ⟨1217,by decide⟩) (atomLeft ⟨1217,by decide⟩) (atomRight ⟨1217,by decide⟩) := by
  have hs : atomSpan ⟨1217,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1217,by decide⟩ = (⟨403129691,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1217,by decide⟩ = (⟨119448263,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1217_0_0j0
  · exact n1217_0_0j1
  · exact n1217_0_0j2
  · exact n1217_0_0j3
  · exact n1217_0_0j4
  · exact n1217_0_0j5
  · exact n1217_0_0j6
  · exact n1217_0_0j7
  · exact n1217_0_0j8
  · exact n1217_0_0j9
  · exact n1217_0_0j10
private theorem n1218_0_0j0 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t0
private theorem n1218_0_0j1 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t1
private theorem n1218_0_0j2 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t2
private theorem n1218_0_0j3 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t3
private theorem n1218_0_0j5 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t5
private theorem n1218_0_0j6 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1218_0_0v (fun _ => activeSpan113) n1218_0_0t6
private theorem n1218_0_0j7 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t7
private theorem n1218_0_0j8 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t8
private theorem n1218_0_0j9 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_0_0v (by simp) n1218_0_0t9
private theorem n1218_1_0j10 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨25801084889,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_1_0v (by simp) n1218_1_0t10
private theorem n1218_1_1j10 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨25801084889,45298483200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1218_1_1v (by simp) n1218_1_1t10
private theorem n1218_0_0j10 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1218_1_0j10 n1218_1_1j10
private theorem n1218_0_0j4 : SpanFeatureComponent (atomOwner ⟨1218,by decide⟩) 113 (⟨119448263,209715200,by decide,by decide⟩ : ℚ) (⟨50393249,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1218_valid endpointValue1219_valid endpointPass1218_4
theorem atomReplay1218 : Numerics.SpanFeatureBounds (atomOwner ⟨1218,by decide⟩) (atomSpan ⟨1218,by decide⟩) (atomLeft ⟨1218,by decide⟩) (atomRight ⟨1218,by decide⟩) := by
  have hs : atomSpan ⟨1218,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1218,by decide⟩ = (⟨119448263,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1218,by decide⟩ = (⟨50393249,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1218_0_0j0
  · exact n1218_0_0j1
  · exact n1218_0_0j2
  · exact n1218_0_0j3
  · exact n1218_0_0j4
  · exact n1218_0_0j5
  · exact n1218_0_0j6
  · exact n1218_0_0j7
  · exact n1218_0_0j8
  · exact n1218_0_0j9
  · exact n1218_0_0j10
private theorem n1219_0_0j0 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t0
private theorem n1219_0_0j1 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t1
private theorem n1219_0_0j2 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t2
private theorem n1219_0_0j3 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t3
private theorem n1219_0_0j5 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t5
private theorem n1219_0_0j6 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1219_0_0v (fun _ => activeSpan113) n1219_0_0t6
private theorem n1219_0_0j7 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t7
private theorem n1219_0_0j8 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t8
private theorem n1219_0_0j9 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_0_0v (by simp) n1219_0_0t9
private theorem n1219_1_0j10 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨955614837,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_1_0v (by simp) n1219_1_0t10
private theorem n1219_1_1j10 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨955614837,1677721600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1219_1_1v (by simp) n1219_1_1t10
private theorem n1219_0_0j10 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1219_1_0j10 n1219_1_1j10
private theorem n1219_0_0j4 : SpanFeatureComponent (atomOwner ⟨1219,by decide⟩) 113 (⟨50393249,88473600,by decide,by decide⟩ : ℚ) (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1219_valid endpointValue1220_valid endpointPass1219_4
theorem atomReplay1219 : Numerics.SpanFeatureBounds (atomOwner ⟨1219,by decide⟩) (atomSpan ⟨1219,by decide⟩) (atomLeft ⟨1219,by decide⟩) (atomRight ⟨1219,by decide⟩) := by
  have hs : atomSpan ⟨1219,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1219,by decide⟩ = (⟨50393249,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1219,by decide⟩ = (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1219_0_0j0
  · exact n1219_0_0j1
  · exact n1219_0_0j2
  · exact n1219_0_0j3
  · exact n1219_0_0j4
  · exact n1219_0_0j5
  · exact n1219_0_0j6
  · exact n1219_0_0j7
  · exact n1219_0_0j8
  · exact n1219_0_0j9
  · exact n1219_0_0j10
private theorem n1220_0_0j0 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t0
private theorem n1220_0_0j1 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t1
private theorem n1220_0_0j2 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t2
private theorem n1220_0_0j3 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t3
private theorem n1220_0_0j5 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t5
private theorem n1220_0_0j6 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1220_0_0v (fun _ => activeSpan113) n1220_0_0t6
private theorem n1220_0_0j7 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t7
private theorem n1220_0_0j8 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t8
private theorem n1220_0_0j9 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_0_0v (by simp) n1220_0_0t9
private theorem n1220_1_0j10 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨25802110333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_1_0v (by simp) n1220_1_0t10
private theorem n1220_1_1j10 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨25802110333,45298483200,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1220_1_1v (by simp) n1220_1_1t10
private theorem n1220_0_0j10 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1220_1_0j10 n1220_1_1j10
private theorem n1220_0_0j4 : SpanFeatureComponent (atomOwner ⟨1220,by decide⟩) 113 (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) (⟨14931923,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1220_valid endpointValue1221_valid endpointPass1220_4
theorem atomReplay1220 : Numerics.SpanFeatureBounds (atomOwner ⟨1220,by decide⟩) (atomSpan ⟨1220,by decide⟩) (atomLeft ⟨1220,by decide⟩) (atomRight ⟨1220,by decide⟩) := by
  have hs : atomSpan ⟨1220,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1220,by decide⟩ = (⟨3225232027,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1220,by decide⟩ = (⟨14931923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1220_0_0j0
  · exact n1220_0_0j1
  · exact n1220_0_0j2
  · exact n1220_0_0j3
  · exact n1220_0_0j4
  · exact n1220_0_0j5
  · exact n1220_0_0j6
  · exact n1220_0_0j7
  · exact n1220_0_0j8
  · exact n1220_0_0j9
  · exact n1220_0_0j10
private theorem n1221_0_0j0 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t0
private theorem n1221_0_0j1 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t1
private theorem n1221_0_0j2 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t2
private theorem n1221_0_0j3 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t3
private theorem n1221_0_0j5 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t5
private theorem n1221_0_0j6 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1221_0_0v (fun _ => activeSpan113) n1221_0_0t6
private theorem n1221_0_0j7 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t7
private theorem n1221_0_0j8 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t8
private theorem n1221_0_0j9 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_0_0v (by simp) n1221_0_0t9
private theorem n1221_1_0j10 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨25802614043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_1_0v (by simp) n1221_1_0t10
private theorem n1221_1_1j10 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨25802614043,45298483200,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1221_1_1v (by simp) n1221_1_1t10
private theorem n1221_0_0j10 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1221_1_0j10 n1221_1_1j10
private theorem n1221_0_0j4 : SpanFeatureComponent (atomOwner ⟨1221,by decide⟩) 113 (⟨14931923,26214400,by decide,by decide⟩ : ℚ) (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1221_valid endpointValue1222_valid endpointPass1221_4
theorem atomReplay1221 : Numerics.SpanFeatureBounds (atomOwner ⟨1221,by decide⟩) (atomSpan ⟨1221,by decide⟩) (atomLeft ⟨1221,by decide⟩) (atomRight ⟨1221,by decide⟩) := by
  have hs : atomSpan ⟨1221,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1221,by decide⟩ = (⟨14931923,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1221,by decide⟩ = (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1221_0_0j0
  · exact n1221_0_0j1
  · exact n1221_0_0j2
  · exact n1221_0_0j3
  · exact n1221_0_0j4
  · exact n1221_0_0j5
  · exact n1221_0_0j6
  · exact n1221_0_0j7
  · exact n1221_0_0j8
  · exact n1221_0_0j9
  · exact n1221_0_0j10
private theorem n1222_0_0j0 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t0
private theorem n1222_0_0j1 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t1
private theorem n1222_0_0j2 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t2
private theorem n1222_0_0j3 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t3
private theorem n1222_0_0j5 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t5
private theorem n1222_0_0j6 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1222_0_0v (fun _ => activeSpan113) n1222_0_0t6
private theorem n1222_0_0j7 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t7
private theorem n1222_0_0j8 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t8
private theorem n1222_0_0j9 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_0_0v (by simp) n1222_0_0t9
private theorem n1222_1_0j10 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨955670803,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_1_0v (by simp) n1222_1_0t10
private theorem n1222_1_1j10 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨955670803,1677721600,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1222_1_1v (by simp) n1222_1_1t10
private theorem n1222_0_0j10 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1222_1_0j10 n1222_1_1j10
private theorem n1222_0_0j4 : SpanFeatureComponent (atomOwner ⟨1222,by decide⟩) 113 (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) (⟨769,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1222_valid endpointValue1223_valid endpointPass1222_4
theorem atomReplay1222 : Numerics.SpanFeatureBounds (atomOwner ⟨1222,by decide⟩) (atomSpan ⟨1222,by decide⟩) (atomLeft ⟨1222,by decide⟩) (atomRight ⟨1222,by decide⟩) := by
  have hs : atomSpan ⟨1222,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1222,by decide⟩ = (⟨3225357953,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1222,by decide⟩ = (⟨769,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1222_0_0j0
  · exact n1222_0_0j1
  · exact n1222_0_0j2
  · exact n1222_0_0j3
  · exact n1222_0_0j4
  · exact n1222_0_0j5
  · exact n1222_0_0j6
  · exact n1222_0_0j7
  · exact n1222_0_0j8
  · exact n1222_0_0j9
  · exact n1222_0_0j10
private theorem n1223_0_0j0 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t0
private theorem n1223_0_0j1 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t1
private theorem n1223_0_0j2 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t2
private theorem n1223_0_0j3 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t3
private theorem n1223_0_0j5 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t5
private theorem n1223_0_0j6 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1223_0_0v (fun _ => activeSpan113) n1223_0_0t6
private theorem n1223_0_0j7 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t7
private theorem n1223_0_0j8 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t8
private theorem n1223_0_0j9 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_0_0v (by simp) n1223_0_0t9
private theorem n1223_1_0j10 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨25803603199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_1_0v (by simp) n1223_1_0t10
private theorem n1223_1_1j10 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨25803603199,45298483200,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1223_1_1v (by simp) n1223_1_1t10
private theorem n1223_0_0j10 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1223_1_0j10 n1223_1_1j10
private theorem n1223_0_0j4 : SpanFeatureComponent (atomOwner ⟨1223,by decide⟩) 113 (⟨769,1350,by decide,by decide⟩ : ℚ) (⟨119462253,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1223_valid endpointValue1224_valid endpointPass1223_4
theorem atomReplay1223 : Numerics.SpanFeatureBounds (atomOwner ⟨1223,by decide⟩) (atomSpan ⟨1223,by decide⟩) (atomLeft ⟨1223,by decide⟩) (atomRight ⟨1223,by decide⟩) := by
  have hs : atomSpan ⟨1223,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1223,by decide⟩ = (⟨769,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1223,by decide⟩ = (⟨119462253,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1223_0_0j0
  · exact n1223_0_0j1
  · exact n1223_0_0j2
  · exact n1223_0_0j3
  · exact n1223_0_0j4
  · exact n1223_0_0j5
  · exact n1223_0_0j6
  · exact n1223_0_0j7
  · exact n1223_0_0j8
  · exact n1223_0_0j9
  · exact n1223_0_0j10
private theorem n1224_0_0j0 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t0
private theorem n1224_0_0j1 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t1
private theorem n1224_0_0j2 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t2
private theorem n1224_0_0j3 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t3
private theorem n1224_0_0j5 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t5
private theorem n1224_0_0j6 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1224_0_0v (fun _ => activeSpan113) n1224_0_0t6
private theorem n1224_0_0j7 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t7
private theorem n1224_0_0j8 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t8
private theorem n1224_0_0j9 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_0_0v (by simp) n1224_0_0t9
private theorem n1224_1_0j10 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨25804088549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_1_0v (by simp) n1224_1_0t10
private theorem n1224_1_1j10 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨25804088549,45298483200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1224_1_1v (by simp) n1224_1_1t10
private theorem n1224_0_0j10 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1224_1_0j10 n1224_1_1j10
private theorem n1224_0_0j4 : SpanFeatureComponent (atomOwner ⟨1224,by decide⟩) 113 (⟨119462253,209715200,by decide,by decide⟩ : ℚ) (⟨403192639,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1224_valid endpointValue1225_valid endpointPass1224_4
theorem atomReplay1224 : Numerics.SpanFeatureBounds (atomOwner ⟨1224,by decide⟩) (atomSpan ⟨1224,by decide⟩) (atomLeft ⟨1224,by decide⟩) (atomRight ⟨1224,by decide⟩) := by
  have hs : atomSpan ⟨1224,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1224,by decide⟩ = (⟨119462253,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1224,by decide⟩ = (⟨403192639,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1224_0_0j0
  · exact n1224_0_0j1
  · exact n1224_0_0j2
  · exact n1224_0_0j3
  · exact n1224_0_0j4
  · exact n1224_0_0j5
  · exact n1224_0_0j6
  · exact n1224_0_0j7
  · exact n1224_0_0j8
  · exact n1224_0_0j9
  · exact n1224_0_0j10
private theorem n1225_0_0j0 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t0
private theorem n1225_0_0j1 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t1
private theorem n1225_0_0j2 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t2
private theorem n1225_0_0j3 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t3
private theorem n1225_0_0j5 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t5
private theorem n1225_0_0j6 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1225_0_0v (fun _ => activeSpan113) n1225_0_0t6
private theorem n1225_0_0j7 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t7
private theorem n1225_0_0j8 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t8
private theorem n1225_0_0j9 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_0_0v (by simp) n1225_0_0t9
private theorem n1225_1_0j10 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨955724729,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_1_0v (by simp) n1225_1_0t10
private theorem n1225_1_1j10 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨955724729,1677721600,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1225_1_1v (by simp) n1225_1_1t10
private theorem n1225_0_0j10 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1225_1_0j10 n1225_1_1j10
private theorem n1225_0_0j4 : SpanFeatureComponent (atomOwner ⟨1225,by decide⟩) 113 (⟨403192639,707788800,by decide,by decide⟩ : ℚ) (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1225_valid endpointValue1226_valid endpointPass1225_4
theorem atomReplay1225 : Numerics.SpanFeatureBounds (atomOwner ⟨1225,by decide⟩) (atomSpan ⟨1225,by decide⟩) (atomLeft ⟨1225,by decide⟩) (atomRight ⟨1225,by decide⟩) := by
  have hs : atomSpan ⟨1225,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1225,by decide⟩ = (⟨403192639,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1225,by decide⟩ = (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1225_0_0j0
  · exact n1225_0_0j1
  · exact n1225_0_0j2
  · exact n1225_0_0j3
  · exact n1225_0_0j4
  · exact n1225_0_0j5
  · exact n1225_0_0j6
  · exact n1225_0_0j7
  · exact n1225_0_0j8
  · exact n1225_0_0j9
  · exact n1225_0_0j10
private theorem n1226_0_0j0 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t0
private theorem n1226_0_0j1 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t1
private theorem n1226_0_0j2 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t2
private theorem n1226_0_0j3 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t3
private theorem n1226_0_0j5 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t5
private theorem n1226_0_0j6 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1226_0_0v (fun _ => activeSpan113) n1226_0_0t6
private theorem n1226_0_0j7 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t7
private theorem n1226_0_0j8 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t8
private theorem n1226_0_0j9 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_0_0v (by simp) n1226_0_0t9
private theorem n1226_1_0j10 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨25805040553,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_1_0v (by simp) n1226_1_0t10
private theorem n1226_1_1j10 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨25805040553,45298483200,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1226_1_1v (by simp) n1226_1_1t10
private theorem n1226_0_0j10 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1226_1_0j10 n1226_1_1j10
private theorem n1226_0_0j4 : SpanFeatureComponent (atomOwner ⟨1226,by decide⟩) 113 (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) (⟨1866701,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1226_valid endpointValue1227_valid endpointPass1226_4
theorem atomReplay1226 : Numerics.SpanFeatureBounds (atomOwner ⟨1226,by decide⟩) (atomSpan ⟨1226,by decide⟩) (atomLeft ⟨1226,by decide⟩) (atomRight ⟨1226,by decide⟩) := by
  have hs : atomSpan ⟨1226,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1226,by decide⟩ = (⟨3225600613,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1226,by decide⟩ = (⟨1866701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1226_0_0j0
  · exact n1226_0_0j1
  · exact n1226_0_0j2
  · exact n1226_0_0j3
  · exact n1226_0_0j4
  · exact n1226_0_0j5
  · exact n1226_0_0j6
  · exact n1226_0_0j7
  · exact n1226_0_0j8
  · exact n1226_0_0j9
  · exact n1226_0_0j10
private theorem n1227_0_0j0 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t0
private theorem n1227_0_0j1 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t1
private theorem n1227_0_0j2 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t2
private theorem n1227_0_0j3 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t3
private theorem n1227_0_0j5 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t5
private theorem n1227_0_0j6 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1227_0_0v (fun _ => activeSpan113) n1227_0_0t6
private theorem n1227_0_0j7 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t7
private theorem n1227_0_0j8 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t8
private theorem n1227_0_0j9 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_0_0v (by simp) n1227_0_0t9
private theorem n1227_1_0j10 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨25805507111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_1_0v (by simp) n1227_1_0t10
private theorem n1227_1_1j10 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨25805507111,45298483200,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1227_1_1v (by simp) n1227_1_1t10
private theorem n1227_0_0j10 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1227_1_0j10 n1227_1_1j10
private theorem n1227_0_0j4 : SpanFeatureComponent (atomOwner ⟨1227,by decide⟩) 113 (⟨1866701,3276800,by decide,by decide⟩ : ℚ) (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1227_valid endpointValue1228_valid endpointPass1227_4
theorem atomReplay1227 : Numerics.SpanFeatureBounds (atomOwner ⟨1227,by decide⟩) (atomSpan ⟨1227,by decide⟩) (atomLeft ⟨1227,by decide⟩) (atomRight ⟨1227,by decide⟩) := by
  have hs : atomSpan ⟨1227,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1227,by decide⟩ = (⟨1866701,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1227,by decide⟩ = (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1227_0_0j0
  · exact n1227_0_0j1
  · exact n1227_0_0j2
  · exact n1227_0_0j3
  · exact n1227_0_0j4
  · exact n1227_0_0j5
  · exact n1227_0_0j6
  · exact n1227_0_0j7
  · exact n1227_0_0j8
  · exact n1227_0_0j9
  · exact n1227_0_0j10
private theorem n1228_0_0j0 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t0
private theorem n1228_0_0j1 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t1
private theorem n1228_0_0j2 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t2
private theorem n1228_0_0j3 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t3
private theorem n1228_0_0j5 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t5
private theorem n1228_0_0j6 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1228_0_0v (fun _ => activeSpan113) n1228_0_0t6
private theorem n1228_0_0j7 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t7
private theorem n1228_0_0j8 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t8
private theorem n1228_0_0j9 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_0_0v (by simp) n1228_0_0t9
private theorem n1228_1_0j10 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨955776567,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_1_0v (by simp) n1228_1_0t10
private theorem n1228_1_1j10 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨955776567,1677721600,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1228_1_1v (by simp) n1228_1_1t10
private theorem n1228_0_0j10 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1228_1_0j10 n1228_1_1j10
private theorem n1228_0_0j4 : SpanFeatureComponent (atomOwner ⟨1228,by decide⟩) 113 (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) (⟨403221797,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1228_valid endpointValue1229_valid endpointPass1228_4
theorem atomReplay1228 : Numerics.SpanFeatureBounds (atomOwner ⟨1228,by decide⟩) (atomSpan ⟨1228,by decide⟩) (atomLeft ⟨1228,by decide⟩) (atomRight ⟨1228,by decide⟩) := by
  have hs : atomSpan ⟨1228,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1228,by decide⟩ = (⟨3225717251,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1228,by decide⟩ = (⟨403221797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1228_0_0j0
  · exact n1228_0_0j1
  · exact n1228_0_0j2
  · exact n1228_0_0j3
  · exact n1228_0_0j4
  · exact n1228_0_0j5
  · exact n1228_0_0j6
  · exact n1228_0_0j7
  · exact n1228_0_0j8
  · exact n1228_0_0j9
  · exact n1228_0_0j10
private theorem n1229_0_0j0 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t0
private theorem n1229_0_0j1 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t1
private theorem n1229_0_0j2 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t2
private theorem n1229_0_0j3 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t3
private theorem n1229_0_0j5 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t5
private theorem n1229_0_0j6 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1229_0_0v (fun _ => activeSpan113) n1229_0_0t6
private theorem n1229_0_0j7 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t7
private theorem n1229_0_0j8 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t8
private theorem n1229_0_0j9 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_0_0v (by simp) n1229_0_0t9
private theorem n1229_1_0j10 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨25806421099,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_1_0v (by simp) n1229_1_0t10
private theorem n1229_1_1j10 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨25806421099,45298483200,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1229_1_1v (by simp) n1229_1_1t10
private theorem n1229_0_0j10 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1229_1_0j10 n1229_1_1j10
private theorem n1229_0_0j4 : SpanFeatureComponent (atomOwner ⟨1229,by decide⟩) 113 (⟨403221797,707788800,by decide,by decide⟩ : ℚ) (⟨119475211,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1229_valid endpointValue1230_valid endpointPass1229_4
theorem atomReplay1229 : Numerics.SpanFeatureBounds (atomOwner ⟨1229,by decide⟩) (atomSpan ⟨1229,by decide⟩) (atomLeft ⟨1229,by decide⟩) (atomRight ⟨1229,by decide⟩) := by
  have hs : atomSpan ⟨1229,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1229,by decide⟩ = (⟨403221797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1229,by decide⟩ = (⟨119475211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1229_0_0j0
  · exact n1229_0_0j1
  · exact n1229_0_0j2
  · exact n1229_0_0j3
  · exact n1229_0_0j4
  · exact n1229_0_0j5
  · exact n1229_0_0j6
  · exact n1229_0_0j7
  · exact n1229_0_0j8
  · exact n1229_0_0j9
  · exact n1229_0_0j10
private theorem n1230_0_0j0 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t0
private theorem n1230_0_0j1 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t1
private theorem n1230_0_0j2 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t2
private theorem n1230_0_0j3 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t3
private theorem n1230_0_0j5 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t5
private theorem n1230_0_0j6 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1230_0_0v (fun _ => activeSpan113) n1230_0_0t6
private theorem n1230_0_0j7 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t7
private theorem n1230_0_0j8 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t8
private theorem n1230_0_0j9 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_0_0v (by simp) n1230_0_0t9
private theorem n1230_1_0j10 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨25806868433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_1_0v (by simp) n1230_1_0t10
private theorem n1230_1_1j10 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨25806868433,45298483200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1230_1_1v (by simp) n1230_1_1t10
private theorem n1230_0_0j10 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1230_1_0j10 n1230_1_1j10
private theorem n1230_0_0j4 : SpanFeatureComponent (atomOwner ⟨1230,by decide⟩) 113 (⟨119475211,209715200,by decide,by decide⟩ : ℚ) (⟨6300559,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1230_valid endpointValue1231_valid endpointPass1230_4
theorem atomReplay1230 : Numerics.SpanFeatureBounds (atomOwner ⟨1230,by decide⟩) (atomSpan ⟨1230,by decide⟩) (atomLeft ⟨1230,by decide⟩) (atomRight ⟨1230,by decide⟩) := by
  have hs : atomSpan ⟨1230,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1230,by decide⟩ = (⟨119475211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1230,by decide⟩ = (⟨6300559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1230_0_0j0
  · exact n1230_0_0j1
  · exact n1230_0_0j2
  · exact n1230_0_0j3
  · exact n1230_0_0j4
  · exact n1230_0_0j5
  · exact n1230_0_0j6
  · exact n1230_0_0j7
  · exact n1230_0_0j8
  · exact n1230_0_0j9
  · exact n1230_0_0j10
private theorem n1231_0_0j0 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t0
private theorem n1231_0_0j1 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t1
private theorem n1231_0_0j2 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t2
private theorem n1231_0_0j3 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t3
private theorem n1231_0_0j5 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t5
private theorem n1231_0_0j6 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1231_0_0v (fun _ => activeSpan113) n1231_0_0t6
private theorem n1231_0_0j7 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t7
private theorem n1231_0_0j8 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t8
private theorem n1231_0_0j9 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_0_0v (by simp) n1231_0_0t9
private theorem n1231_1_0j10 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨955826269,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_1_0v (by simp) n1231_1_0t10
private theorem n1231_1_1j10 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨955826269,1677721600,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1231_1_1v (by simp) n1231_1_1t10
private theorem n1231_0_0j10 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1231_1_0j10 n1231_1_1j10
private theorem n1231_0_0j4 : SpanFeatureComponent (atomOwner ⟨1231,by decide⟩) 113 (⟨6300559,11059200,by decide,by decide⟩ : ℚ) (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1231_valid endpointValue1232_valid endpointPass1231_4
theorem atomReplay1231 : Numerics.SpanFeatureBounds (atomOwner ⟨1231,by decide⟩) (atomSpan ⟨1231,by decide⟩) (atomLeft ⟨1231,by decide⟩) (atomRight ⟨1231,by decide⟩) := by
  have hs : atomSpan ⟨1231,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1231,by decide⟩ = (⟨6300559,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1231,by decide⟩ = (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1231_0_0j0
  · exact n1231_0_0j1
  · exact n1231_0_0j2
  · exact n1231_0_0j3
  · exact n1231_0_0j4
  · exact n1231_0_0j5
  · exact n1231_0_0j6
  · exact n1231_0_0j7
  · exact n1231_0_0j8
  · exact n1231_0_0j9
  · exact n1231_0_0j10
private theorem n1232_0_0j0 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t0
private theorem n1232_0_0j1 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t1
private theorem n1232_0_0j2 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t2
private theorem n1232_0_0j3 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t3
private theorem n1232_0_0j5 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t5
private theorem n1232_0_0j6 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1232_0_0v (fun _ => activeSpan113) n1232_0_0t6
private theorem n1232_0_0j7 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t7
private theorem n1232_0_0j8 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t8
private theorem n1232_0_0j9 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_0_0v (by simp) n1232_0_0t9
private theorem n1232_1_0j10 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨25807743541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_1_0v (by simp) n1232_1_0t10
private theorem n1232_1_1j10 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨25807743541,45298483200,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1232_1_1v (by simp) n1232_1_1t10
private theorem n1232_0_0j10 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1232_1_0j10 n1232_1_1j10
private theorem n1232_0_0j4 : SpanFeatureComponent (atomOwner ⟨1232,by decide⟩) 113 (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) (⟨14935161,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1232_valid endpointValue1233_valid endpointPass1232_4
theorem atomReplay1232 : Numerics.SpanFeatureBounds (atomOwner ⟨1232,by decide⟩) (atomSpan ⟨1232,by decide⟩) (atomLeft ⟨1232,by decide⟩) (atomRight ⟨1232,by decide⟩) := by
  have hs : atomSpan ⟨1232,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1232,by decide⟩ = (⟨3225940903,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1232,by decide⟩ = (⟨14935161,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1232_0_0j0
  · exact n1232_0_0j1
  · exact n1232_0_0j2
  · exact n1232_0_0j3
  · exact n1232_0_0j4
  · exact n1232_0_0j5
  · exact n1232_0_0j6
  · exact n1232_0_0j7
  · exact n1232_0_0j8
  · exact n1232_0_0j9
  · exact n1232_0_0j10
private theorem n1233_0_0j0 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t0
private theorem n1233_0_0j1 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t1
private theorem n1233_0_0j2 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t2
private theorem n1233_0_0j3 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t3
private theorem n1233_0_0j5 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t5
private theorem n1233_0_0j6 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1233_0_0v (fun _ => activeSpan113) n1233_0_0t6
private theorem n1233_0_0j7 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t7
private theorem n1233_0_0j8 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t8
private theorem n1233_0_0j9 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_0_0v (by simp) n1233_0_0t9
private theorem n1233_1_0j10 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨25808171219,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_1_0v (by simp) n1233_1_0t10
private theorem n1233_1_1j10 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨25808171219,45298483200,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1233_1_1v (by simp) n1233_1_1t10
private theorem n1233_0_0j10 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1233_1_0j10 n1233_1_1j10
private theorem n1233_0_0j4 : SpanFeatureComponent (atomOwner ⟨1233,by decide⟩) 113 (⟨14935161,26214400,by decide,by decide⟩ : ℚ) (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1233_valid endpointValue1234_valid endpointPass1233_4
theorem atomReplay1233 : Numerics.SpanFeatureBounds (atomOwner ⟨1233,by decide⟩) (atomSpan ⟨1233,by decide⟩) (atomLeft ⟨1233,by decide⟩) (atomRight ⟨1233,by decide⟩) := by
  have hs : atomSpan ⟨1233,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1233,by decide⟩ = (⟨14935161,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1233,by decide⟩ = (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1233_0_0j0
  · exact n1233_0_0j1
  · exact n1233_0_0j2
  · exact n1233_0_0j3
  · exact n1233_0_0j4
  · exact n1233_0_0j5
  · exact n1233_0_0j6
  · exact n1233_0_0j7
  · exact n1233_0_0j8
  · exact n1233_0_0j9
  · exact n1233_0_0j10
private theorem n1234_0_0j0 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t0
private theorem n1234_0_0j1 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t1
private theorem n1234_0_0j2 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t2
private theorem n1234_0_0j3 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t3
private theorem n1234_0_0j5 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t5
private theorem n1234_0_0j6 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1234_0_0v (fun _ => activeSpan113) n1234_0_0t6
private theorem n1234_0_0j7 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t7
private theorem n1234_0_0j8 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t8
private theorem n1234_0_0j9 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_0_0v (by simp) n1234_0_0t9
private theorem n1234_1_0j10 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨955873787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_1_0v (by simp) n1234_1_0t10
private theorem n1234_1_1j10 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨955873787,1677721600,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1234_1_1v (by simp) n1234_1_1t10
private theorem n1234_0_0j10 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1234_1_0j10 n1234_1_1j10
private theorem n1234_0_0j4 : SpanFeatureComponent (atomOwner ⟨1234,by decide⟩) 113 (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) (⟨50407813,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1234_valid endpointValue1235_valid endpointPass1234_4
theorem atomReplay1234 : Numerics.SpanFeatureBounds (atomOwner ⟨1234,by decide⟩) (atomSpan ⟨1234,by decide⟩) (atomLeft ⟨1234,by decide⟩) (atomRight ⟨1234,by decide⟩) := by
  have hs : atomSpan ⟨1234,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1234,by decide⟩ = (⟨3226047821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1234,by decide⟩ = (⟨50407813,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1234_0_0j0
  · exact n1234_0_0j1
  · exact n1234_0_0j2
  · exact n1234_0_0j3
  · exact n1234_0_0j4
  · exact n1234_0_0j5
  · exact n1234_0_0j6
  · exact n1234_0_0j7
  · exact n1234_0_0j8
  · exact n1234_0_0j9
  · exact n1234_0_0j10
private theorem n1235_0_0j0 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t0
private theorem n1235_0_0j1 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t1
private theorem n1235_0_0j2 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t2
private theorem n1235_0_0j3 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t3
private theorem n1235_0_0j5 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t5
private theorem n1235_0_0j6 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1235_0_0v (fun _ => activeSpan113) n1235_0_0t6
private theorem n1235_0_0j7 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t7
private theorem n1235_0_0j8 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t8
private theorem n1235_0_0j9 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_0_0v (by simp) n1235_0_0t9
private theorem n1235_1_0j10 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨25809006583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_1_0v (by simp) n1235_1_0t10
private theorem n1235_1_1j10 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨25809006583,45298483200,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1235_1_1v (by simp) n1235_1_1t10
private theorem n1235_0_0j10 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1235_1_0j10 n1235_1_1j10
private theorem n1235_0_0j4 : SpanFeatureComponent (atomOwner ⟨1235,by decide⟩) 113 (⟨50407813,88473600,by decide,by decide⟩ : ℚ) (⟨119487089,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1235_valid endpointValue1236_valid endpointPass1235_4
theorem atomReplay1235 : Numerics.SpanFeatureBounds (atomOwner ⟨1235,by decide⟩) (atomSpan ⟨1235,by decide⟩) (atomLeft ⟨1235,by decide⟩) (atomRight ⟨1235,by decide⟩) := by
  have hs : atomSpan ⟨1235,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1235,by decide⟩ = (⟨50407813,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1235,by decide⟩ = (⟨119487089,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1235_0_0j0
  · exact n1235_0_0j1
  · exact n1235_0_0j2
  · exact n1235_0_0j3
  · exact n1235_0_0j4
  · exact n1235_0_0j5
  · exact n1235_0_0j6
  · exact n1235_0_0j7
  · exact n1235_0_0j8
  · exact n1235_0_0j9
  · exact n1235_0_0j10
private theorem n1236_0_0j0 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t0
private theorem n1236_0_0j1 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t1
private theorem n1236_0_0j2 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t2
private theorem n1236_0_0j3 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t3
private theorem n1236_0_0j5 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t5
private theorem n1236_0_0j6 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1236_0_0v (fun _ => activeSpan113) n1236_0_0t6
private theorem n1236_0_0j7 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t7
private theorem n1236_0_0j8 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t8
private theorem n1236_0_0j9 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_0_0v (by simp) n1236_0_0t9
private theorem n1236_1_0j10 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨25809414173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_1_0v (by simp) n1236_1_0t10
private theorem n1236_1_1j10 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨25809414173,45298483200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1236_1_1v (by simp) n1236_1_1t10
private theorem n1236_0_0j10 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1236_1_0j10 n1236_1_1j10
private theorem n1236_0_0j4 : SpanFeatureComponent (atomOwner ⟨1236,by decide⟩) 113 (⟨119487089,209715200,by decide,by decide⟩ : ℚ) (⟨403275241,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1236_valid endpointValue1237_valid endpointPass1236_4
theorem atomReplay1236 : Numerics.SpanFeatureBounds (atomOwner ⟨1236,by decide⟩) (atomSpan ⟨1236,by decide⟩) (atomLeft ⟨1236,by decide⟩) (atomRight ⟨1236,by decide⟩) := by
  have hs : atomSpan ⟨1236,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1236,by decide⟩ = (⟨119487089,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1236,by decide⟩ = (⟨403275241,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1236_0_0j0
  · exact n1236_0_0j1
  · exact n1236_0_0j2
  · exact n1236_0_0j3
  · exact n1236_0_0j4
  · exact n1236_0_0j5
  · exact n1236_0_0j6
  · exact n1236_0_0j7
  · exact n1236_0_0j8
  · exact n1236_0_0j9
  · exact n1236_0_0j10
private theorem n1237_0_0j0 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t0
private theorem n1237_0_0j1 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t1
private theorem n1237_0_0j2 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t2
private theorem n1237_0_0j3 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t3
private theorem n1237_0_0j5 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t5
private theorem n1237_0_0j6 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1237_0_0v (fun _ => activeSpan113) n1237_0_0t6
private theorem n1237_0_0j7 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t7
private theorem n1237_0_0j8 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t8
private theorem n1237_0_0j9 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_0_0v (by simp) n1237_0_0t9
private theorem n1237_1_0j10 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨955919073,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_1_0v (by simp) n1237_1_0t10
private theorem n1237_1_1j10 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨955919073,1677721600,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1237_1_1v (by simp) n1237_1_1t10
private theorem n1237_0_0j10 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1237_1_0j10 n1237_1_1j10
private theorem n1237_0_0j4 : SpanFeatureComponent (atomOwner ⟨1237,by decide⟩) 113 (⟨403275241,707788800,by decide,by decide⟩ : ℚ) (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1237_valid endpointValue1238_valid endpointPass1237_4
theorem atomReplay1237 : Numerics.SpanFeatureBounds (atomOwner ⟨1237,by decide⟩) (atomSpan ⟨1237,by decide⟩) (atomLeft ⟨1237,by decide⟩) (atomRight ⟨1237,by decide⟩) := by
  have hs : atomSpan ⟨1237,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1237,by decide⟩ = (⟨403275241,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1237,by decide⟩ = (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1237_0_0j0
  · exact n1237_0_0j1
  · exact n1237_0_0j2
  · exact n1237_0_0j3
  · exact n1237_0_0j4
  · exact n1237_0_0j5
  · exact n1237_0_0j6
  · exact n1237_0_0j7
  · exact n1237_0_0j8
  · exact n1237_0_0j9
  · exact n1237_0_0j10
private theorem n1238_0_0j0 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t0
private theorem n1238_0_0j1 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t1
private theorem n1238_0_0j2 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t2
private theorem n1238_0_0j3 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t3
private theorem n1238_0_0j5 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t5
private theorem n1238_0_0j6 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1238_0_0v (fun _ => activeSpan113) n1238_0_0t6
private theorem n1238_0_0j7 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t7
private theorem n1238_0_0j8 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t8
private theorem n1238_0_0j9 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_0_0v (by simp) n1238_0_0t9
private theorem n1238_1_0j10 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨25810208929,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_1_0v (by simp) n1238_1_0t10
private theorem n1238_1_1j10 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨25810208929,45298483200,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1238_1_1v (by simp) n1238_1_1t10
private theorem n1238_0_0j10 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1238_1_0j10 n1238_1_1j10
private theorem n1238_0_0j4 : SpanFeatureComponent (atomOwner ⟨1238,by decide⟩) 113 (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) (⟨29173,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1238_valid endpointValue1239_valid endpointPass1238_4
theorem atomReplay1238 : Numerics.SpanFeatureBounds (atomOwner ⟨1238,by decide⟩) (atomSpan ⟨1238,by decide⟩) (atomLeft ⟨1238,by decide⟩) (atomRight ⟨1238,by decide⟩) := by
  have hs : atomSpan ⟨1238,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1238,by decide⟩ = (⟨3226251601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1238,by decide⟩ = (⟨29173,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1238_0_0j0
  · exact n1238_0_0j1
  · exact n1238_0_0j2
  · exact n1238_0_0j3
  · exact n1238_0_0j4
  · exact n1238_0_0j5
  · exact n1238_0_0j6
  · exact n1238_0_0j7
  · exact n1238_0_0j8
  · exact n1238_0_0j9
  · exact n1238_0_0j10
private theorem n1239_0_0j0 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t0
private theorem n1239_0_0j1 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t1
private theorem n1239_0_0j2 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t2
private theorem n1239_0_0j3 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t3
private theorem n1239_0_0j5 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t5
private theorem n1239_0_0j6 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1239_0_0v (fun _ => activeSpan113) n1239_0_0t6
private theorem n1239_0_0j7 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t7
private theorem n1239_0_0j8 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t8
private theorem n1239_0_0j9 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_0_0v (by simp) n1239_0_0t9
private theorem n1239_1_0j10 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨25810595999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_1_0v (by simp) n1239_1_0t10
private theorem n1239_1_1j10 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨25810595999,45298483200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1239_1_1v (by simp) n1239_1_1t10
private theorem n1239_0_0j10 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1239_1_0j10 n1239_1_1j10
private theorem n1239_0_0j4 : SpanFeatureComponent (atomOwner ⟨1239,by decide⟩) 113 (⟨29173,51200,by decide,by decide⟩ : ℚ) (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1239_valid endpointValue1240_valid endpointPass1239_4
theorem atomReplay1239 : Numerics.SpanFeatureBounds (atomOwner ⟨1239,by decide⟩) (atomSpan ⟨1239,by decide⟩) (atomLeft ⟨1239,by decide⟩) (atomRight ⟨1239,by decide⟩) := by
  have hs : atomSpan ⟨1239,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1239,by decide⟩ = (⟨29173,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1239,by decide⟩ = (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1239_0_0j0
  · exact n1239_0_0j1
  · exact n1239_0_0j2
  · exact n1239_0_0j3
  · exact n1239_0_0j4
  · exact n1239_0_0j5
  · exact n1239_0_0j6
  · exact n1239_0_0j7
  · exact n1239_0_0j8
  · exact n1239_0_0j9
  · exact n1239_0_0j10
private theorem n1240_0_0j0 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t0
private theorem n1240_0_0j1 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t1
private theorem n1240_0_0j2 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t2
private theorem n1240_0_0j3 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t3
private theorem n1240_0_0j5 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t5
private theorem n1240_0_0j6 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1240_0_0v (fun _ => activeSpan113) n1240_0_0t6
private theorem n1240_0_0j7 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t7
private theorem n1240_0_0j8 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t8
private theorem n1240_0_0j9 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_0_0v (by simp) n1240_0_0t9
private theorem n1240_1_0j10 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨955962079,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_1_0v (by simp) n1240_1_0t10
private theorem n1240_1_1j10 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨955962079,1677721600,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1240_1_1v (by simp) n1240_1_1t10
private theorem n1240_0_0j10 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1240_1_0j10 n1240_1_1j10
private theorem n1240_0_0j4 : SpanFeatureComponent (atomOwner ⟨1240,by decide⟩) 113 (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) (⟨403299431,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1240_valid endpointValue1241_valid endpointPass1240_4
theorem atomReplay1240 : Numerics.SpanFeatureBounds (atomOwner ⟨1240,by decide⟩) (atomSpan ⟨1240,by decide⟩) (atomLeft ⟨1240,by decide⟩) (atomRight ⟨1240,by decide⟩) := by
  have hs : atomSpan ⟨1240,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1240,by decide⟩ = (⟨3226348367,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1240,by decide⟩ = (⟨403299431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1240_0_0j0
  · exact n1240_0_0j1
  · exact n1240_0_0j2
  · exact n1240_0_0j3
  · exact n1240_0_0j4
  · exact n1240_0_0j5
  · exact n1240_0_0j6
  · exact n1240_0_0j7
  · exact n1240_0_0j8
  · exact n1240_0_0j9
  · exact n1240_0_0j10
private theorem n1241_0_0j0 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t0
private theorem n1241_0_0j1 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t1
private theorem n1241_0_0j2 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t2
private theorem n1241_0_0j3 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t3
private theorem n1241_0_0j5 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t5
private theorem n1241_0_0j6 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1241_0_0v (fun _ => activeSpan113) n1241_0_0t6
private theorem n1241_0_0j7 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t7
private theorem n1241_0_0j8 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t8
private theorem n1241_0_0j9 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_0_0v (by simp) n1241_0_0t9
private theorem n1241_1_0j10 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨25811349283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_1_0v (by simp) n1241_1_0t10
private theorem n1241_1_1j10 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨25811349283,45298483200,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1241_1_1v (by simp) n1241_1_1t10
private theorem n1241_0_0j10 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1241_1_0j10 n1241_1_1j10
private theorem n1241_0_0j4 : SpanFeatureComponent (atomOwner ⟨1241,by decide⟩) 113 (⟨403299431,707788800,by decide,by decide⟩ : ℚ) (⟨119497839,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1241_valid endpointValue1242_valid endpointPass1241_4
theorem atomReplay1241 : Numerics.SpanFeatureBounds (atomOwner ⟨1241,by decide⟩) (atomSpan ⟨1241,by decide⟩) (atomLeft ⟨1241,by decide⟩) (atomRight ⟨1241,by decide⟩) := by
  have hs : atomSpan ⟨1241,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1241,by decide⟩ = (⟨403299431,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1241,by decide⟩ = (⟨119497839,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1241_0_0j0
  · exact n1241_0_0j1
  · exact n1241_0_0j2
  · exact n1241_0_0j3
  · exact n1241_0_0j4
  · exact n1241_0_0j5
  · exact n1241_0_0j6
  · exact n1241_0_0j7
  · exact n1241_0_0j8
  · exact n1241_0_0j9
  · exact n1241_0_0j10
private theorem n1242_0_0j0 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t0
private theorem n1242_0_0j1 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t1
private theorem n1242_0_0j2 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t2
private theorem n1242_0_0j3 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t3
private theorem n1242_0_0j5 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t5
private theorem n1242_0_0j6 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1242_0_0v (fun _ => activeSpan113) n1242_0_0t6
private theorem n1242_0_0j7 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t7
private theorem n1242_0_0j8 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t8
private theorem n1242_0_0j9 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_0_0v (by simp) n1242_0_0t9
private theorem n1242_1_0j10 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨25811715401,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_1_0v (by simp) n1242_1_0t10
private theorem n1242_1_1j10 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨25811715401,45298483200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1242_1_1v (by simp) n1242_1_1t10
private theorem n1242_0_0j10 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1242_1_0j10 n1242_1_1j10
private theorem n1242_0_0j4 : SpanFeatureComponent (atomOwner ⟨1242,by decide⟩) 113 (⟨119497839,209715200,by decide,by decide⟩ : ℚ) (⟨50413859,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1242_valid endpointValue1243_valid endpointPass1242_4
theorem atomReplay1242 : Numerics.SpanFeatureBounds (atomOwner ⟨1242,by decide⟩) (atomSpan ⟨1242,by decide⟩) (atomLeft ⟨1242,by decide⟩) (atomRight ⟨1242,by decide⟩) := by
  have hs : atomSpan ⟨1242,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1242,by decide⟩ = (⟨119497839,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1242,by decide⟩ = (⟨50413859,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1242_0_0j0
  · exact n1242_0_0j1
  · exact n1242_0_0j2
  · exact n1242_0_0j3
  · exact n1242_0_0j4
  · exact n1242_0_0j5
  · exact n1242_0_0j6
  · exact n1242_0_0j7
  · exact n1242_0_0j8
  · exact n1242_0_0j9
  · exact n1242_0_0j10
private theorem n1243_0_0j0 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t0
private theorem n1243_0_0j1 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t1
private theorem n1243_0_0j2 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t2
private theorem n1243_0_0j3 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t3
private theorem n1243_0_0j5 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t5
private theorem n1243_0_0j6 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1243_0_0v (fun _ => activeSpan113) n1243_0_0t6
private theorem n1243_0_0j7 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t7
private theorem n1243_0_0j8 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t8
private theorem n1243_0_0j9 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_0_0v (by simp) n1243_0_0t9
private theorem n1243_1_0j10 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨956002757,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_1_0v (by simp) n1243_1_0t10
private theorem n1243_1_1j10 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨956002757,1677721600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1243_1_1v (by simp) n1243_1_1t10
private theorem n1243_0_0j10 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1243_1_0j10 n1243_1_1j10
private theorem n1243_0_0j4 : SpanFeatureComponent (atomOwner ⟨1243,by decide⟩) 113 (⟨50413859,88473600,by decide,by decide⟩ : ℚ) (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1243_valid endpointValue1244_valid endpointPass1243_4
theorem atomReplay1243 : Numerics.SpanFeatureBounds (atomOwner ⟨1243,by decide⟩) (atomSpan ⟨1243,by decide⟩) (atomLeft ⟨1243,by decide⟩) (atomRight ⟨1243,by decide⟩) := by
  have hs : atomSpan ⟨1243,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1243,by decide⟩ = (⟨50413859,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1243,by decide⟩ = (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1243_0_0j0
  · exact n1243_0_0j1
  · exact n1243_0_0j2
  · exact n1243_0_0j3
  · exact n1243_0_0j4
  · exact n1243_0_0j5
  · exact n1243_0_0j6
  · exact n1243_0_0j7
  · exact n1243_0_0j8
  · exact n1243_0_0j9
  · exact n1243_0_0j10
private theorem n1244_0_0j0 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t0
private theorem n1244_0_0j1 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t1
private theorem n1244_0_0j2 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t2
private theorem n1244_0_0j3 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t3
private theorem n1244_0_0j5 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t5
private theorem n1244_0_0j6 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1244_0_0v (fun _ => activeSpan113) n1244_0_0t6
private theorem n1244_0_0j7 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t7
private theorem n1244_0_0j8 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t8
private theorem n1244_0_0j9 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_0_0v (by simp) n1244_0_0t9
private theorem n1244_1_0j10 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨25812426349,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_1_0v (by simp) n1244_1_0t10
private theorem n1244_1_1j10 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨25812426349,45298483200,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1244_1_1v (by simp) n1244_1_1t10
private theorem n1244_0_0j10 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1244_1_0j10 n1244_1_1j10
private theorem n1244_0_0j4 : SpanFeatureComponent (atomOwner ⟨1244,by decide⟩) 113 (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) (⟨14937847,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1244_valid endpointValue1245_valid endpointPass1244_4
theorem atomReplay1244 : Numerics.SpanFeatureBounds (atomOwner ⟨1244,by decide⟩) (atomSpan ⟨1244,by decide⟩) (atomLeft ⟨1244,by decide⟩) (atomRight ⟨1244,by decide⟩) := by
  have hs : atomSpan ⟨1244,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1244,by decide⟩ = (⟨3226531411,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1244,by decide⟩ = (⟨14937847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1244_0_0j0
  · exact n1244_0_0j1
  · exact n1244_0_0j2
  · exact n1244_0_0j3
  · exact n1244_0_0j4
  · exact n1244_0_0j5
  · exact n1244_0_0j6
  · exact n1244_0_0j7
  · exact n1244_0_0j8
  · exact n1244_0_0j9
  · exact n1244_0_0j10
private theorem n1245_0_0j0 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t0
private theorem n1245_0_0j1 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t1
private theorem n1245_0_0j2 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t2
private theorem n1245_0_0j3 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t3
private theorem n1245_0_0j5 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t5
private theorem n1245_0_0j6 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1245_0_0v (fun _ => activeSpan113) n1245_0_0t6
private theorem n1245_0_0j7 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t7
private theorem n1245_0_0j8 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t8
private theorem n1245_0_0j9 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_0_0v (by simp) n1245_0_0t9
private theorem n1245_1_0j10 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨25812771083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_1_0v (by simp) n1245_1_0t10
private theorem n1245_1_1j10 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨25812771083,45298483200,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1245_1_1v (by simp) n1245_1_1t10
private theorem n1245_0_0j10 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1245_1_0j10 n1245_1_1j10
private theorem n1245_0_0j4 : SpanFeatureComponent (atomOwner ⟨1245,by decide⟩) 113 (⟨14937847,26214400,by decide,by decide⟩ : ℚ) (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1245_valid endpointValue1246_valid endpointPass1245_4
theorem atomReplay1245 : Numerics.SpanFeatureBounds (atomOwner ⟨1245,by decide⟩) (atomSpan ⟨1245,by decide⟩) (atomLeft ⟨1245,by decide⟩) (atomRight ⟨1245,by decide⟩) := by
  have hs : atomSpan ⟨1245,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1245,by decide⟩ = (⟨14937847,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1245,by decide⟩ = (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1245_0_0j0
  · exact n1245_0_0j1
  · exact n1245_0_0j2
  · exact n1245_0_0j3
  · exact n1245_0_0j4
  · exact n1245_0_0j5
  · exact n1245_0_0j6
  · exact n1245_0_0j7
  · exact n1245_0_0j8
  · exact n1245_0_0j9
  · exact n1245_0_0j10
private theorem n1246_0_0j0 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t0
private theorem n1246_0_0j1 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t1
private theorem n1246_0_0j2 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t2
private theorem n1246_0_0j3 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t3
private theorem n1246_0_0j5 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t5
private theorem n1246_0_0j6 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1246_0_0v (fun _ => activeSpan113) n1246_0_0t6
private theorem n1246_0_0j7 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t7
private theorem n1246_0_0j8 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t8
private theorem n1246_0_0j9 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t9
private theorem n1246_0_0j10 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1246_0_0v (by simp) n1246_0_0t10
private theorem n1246_0_0j4 : SpanFeatureComponent (atomOwner ⟨1246,by decide⟩) 113 (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1246_valid endpointValue1247_valid endpointPass1246_4
theorem atomReplay1246 : Numerics.SpanFeatureBounds (atomOwner ⟨1246,by decide⟩) (atomSpan ⟨1246,by decide⟩) (atomLeft ⟨1246,by decide⟩) (atomRight ⟨1246,by decide⟩) := by
  have hs : atomSpan ⟨1246,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1246,by decide⟩ = (⟨3226617593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1246,by decide⟩ = (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1246_0_0j0
  · exact n1246_0_0j1
  · exact n1246_0_0j2
  · exact n1246_0_0j3
  · exact n1246_0_0j4
  · exact n1246_0_0j5
  · exact n1246_0_0j6
  · exact n1246_0_0j7
  · exact n1246_0_0j8
  · exact n1246_0_0j9
  · exact n1246_0_0j10
private theorem n1247_0_0j0 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t0
private theorem n1247_0_0j1 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t1
private theorem n1247_0_0j2 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t2
private theorem n1247_0_0j3 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t3
private theorem n1247_0_0j5 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t5
private theorem n1247_0_0j6 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1247_0_0v (fun _ => activeSpan113) n1247_0_0t6
private theorem n1247_0_0j7 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t7
private theorem n1247_0_0j8 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t8
private theorem n1247_0_0j9 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t9
private theorem n1247_0_0j10 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1247_0_0v (by simp) n1247_0_0t10
private theorem n1247_0_0j4 : SpanFeatureComponent (atomOwner ⟨1247,by decide⟩) 113 (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) (⟨6302069,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1247_valid endpointValue1248_valid endpointPass1247_4
theorem atomReplay1247 : Numerics.SpanFeatureBounds (atomOwner ⟨1247,by decide⟩) (atomSpan ⟨1247,by decide⟩) (atomLeft ⟨1247,by decide⟩) (atomRight ⟨1247,by decide⟩) := by
  have hs : atomSpan ⟨1247,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1247,by decide⟩ = (⟨956041059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1247,by decide⟩ = (⟨6302069,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1247_0_0j0
  · exact n1247_0_0j1
  · exact n1247_0_0j2
  · exact n1247_0_0j3
  · exact n1247_0_0j4
  · exact n1247_0_0j5
  · exact n1247_0_0j6
  · exact n1247_0_0j7
  · exact n1247_0_0j8
  · exact n1247_0_0j9
  · exact n1247_0_0j10

theorem replayPart38 : CoversIndices AtomReplayed 1216 1248 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1216 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1216
  · intro h
    exact atomReplay1217
  · intro h
    exact atomReplay1218
  · intro h
    exact atomReplay1219
  · intro h
    exact atomReplay1220
  · intro h
    exact atomReplay1221
  · intro h
    exact atomReplay1222
  · intro h
    exact atomReplay1223
  · intro h
    exact atomReplay1224
  · intro h
    exact atomReplay1225
  · intro h
    exact atomReplay1226
  · intro h
    exact atomReplay1227
  · intro h
    exact atomReplay1228
  · intro h
    exact atomReplay1229
  · intro h
    exact atomReplay1230
  · intro h
    exact atomReplay1231
  · intro h
    exact atomReplay1232
  · intro h
    exact atomReplay1233
  · intro h
    exact atomReplay1234
  · intro h
    exact atomReplay1235
  · intro h
    exact atomReplay1236
  · intro h
    exact atomReplay1237
  · intro h
    exact atomReplay1238
  · intro h
    exact atomReplay1239
  · intro h
    exact atomReplay1240
  · intro h
    exact atomReplay1241
  · intro h
    exact atomReplay1242
  · intro h
    exact atomReplay1243
  · intro h
    exact atomReplay1244
  · intro h
    exact atomReplay1245
  · intro h
    exact atomReplay1246
  · intro h
    exact atomReplay1247
end Frankl.CertificateFeature
