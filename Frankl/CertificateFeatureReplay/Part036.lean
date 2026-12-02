import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part036
import Frankl.CertificateFeatureReplay.Part034
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1152_0_0j0 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t0
private theorem n1152_0_0j1 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t1
private theorem n1152_0_0j2 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t2
private theorem n1152_0_0j3 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t3
private theorem n1152_0_0j5 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t5
private theorem n1152_0_0j6 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1152_0_0v (fun _ => activeSpan113) n1152_0_0t6
private theorem n1152_0_0j7 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t7
private theorem n1152_0_0j8 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t8
private theorem n1152_0_0j9 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_0_0v (by simp) n1152_0_0t9
private theorem n1152_4_0j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨25672435183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_4_0v (by simp) n1152_4_0t10
private theorem n1152_4_1j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨25672435183,45298483200,by decide,by decide⟩ : ℚ) (⟨118855829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_4_1v (by simp) n1152_4_1t10
private theorem n1152_3_0j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨118855829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_4_0j10 n1152_4_1j10
private theorem n1152_3_1j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨118855829,209715200,by decide,by decide⟩ : ℚ) (⟨401151691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_3_1v (by simp) n1152_3_1t10
private theorem n1152_2_0j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨401151691,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_3_0j10 n1152_3_1j10
private theorem n1152_2_1j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨401151691,707788800,by decide,by decide⟩ : ℚ) (⟨1857307,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_2_1v (by simp) n1152_2_1t10
private theorem n1152_1_0j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨1857307,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_2_0j10 n1152_2_1j10
private theorem n1152_2_2j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨1857307,3276800,by decide,by decide⟩ : ℚ) (⟨401205041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_2_2v (by simp) n1152_2_2t10
private theorem n1152_3_6j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨401205041,707788800,by decide,by decide⟩ : ℚ) (⟨118879539,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_3_6v (by simp) n1152_3_6t10
private theorem n1152_4_14j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨118879539,209715200,by decide,by decide⟩ : ℚ) (⟨25678409921,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_4_14v (by simp) n1152_4_14t10
private theorem n1152_4_15j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨25678409921,45298483200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1152_4_15v (by simp) n1152_4_15t10
private theorem n1152_3_7j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨118879539,209715200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_4_14j10 n1152_4_15j10
private theorem n1152_2_3j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨401205041,707788800,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_3_6j10 n1152_3_7j10
private theorem n1152_1_1j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨1857307,3276800,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_2_2j10 n1152_2_3j10
private theorem n1152_0_0j10 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1152_1_0j10 n1152_1_1j10
private theorem n1152_0_0j4 : SpanFeatureComponent (atomOwner ⟨1152,by decide⟩) 113 (⟨6267581,11059200,by decide,by decide⟩ : ℚ) (⟨97957,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1152_valid endpointValue1153_valid endpointPass1152_4
theorem atomReplay1152 : Numerics.SpanFeatureBounds (atomOwner ⟨1152,by decide⟩) (atomSpan ⟨1152,by decide⟩) (atomLeft ⟨1152,by decide⟩) (atomRight ⟨1152,by decide⟩) := by
  have hs : atomSpan ⟨1152,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1152,by decide⟩ = (⟨6267581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1152,by decide⟩ = (⟨97957,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1152_0_0j0
  · exact n1152_0_0j1
  · exact n1152_0_0j2
  · exact n1152_0_0j3
  · exact n1152_0_0j4
  · exact n1152_0_0j5
  · exact n1152_0_0j6
  · exact n1152_0_0j7
  · exact n1152_0_0j8
  · exact n1152_0_0j9
  · exact n1152_0_0j10
private theorem n1153_0_0j0 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t0
private theorem n1153_0_0j1 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t1
private theorem n1153_0_0j2 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t2
private theorem n1153_0_0j3 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t3
private theorem n1153_0_0j5 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t5
private theorem n1153_0_0j6 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1153_0_0v (fun _ => activeSpan113) n1153_0_0t6
private theorem n1153_0_0j7 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t7
private theorem n1153_0_0j8 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t8
private theorem n1153_0_0j9 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_0_0v (by simp) n1153_0_0t9
private theorem n1153_3_0j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨951084077,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_3_0v (by simp) n1153_3_0t10
private theorem n1153_3_1j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨951084077,1677721600,by decide,by decide⟩ : ℚ) (⟨3209962591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_3_1v (by simp) n1153_3_1t10
private theorem n1153_2_0j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨3209962591,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1153_3_0j10 n1153_3_1j10
private theorem n1153_2_1j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨3209962591,5662310400,by decide,by decide⟩ : ℚ) (⟨14861437,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_2_1v (by simp) n1153_2_1t10
private theorem n1153_1_0j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨14861437,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1153_2_0j10 n1153_2_1j10
private theorem n1153_2_2j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨14861437,26214400,by decide,by decide⟩ : ℚ) (⟨3210178373,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_2_2v (by simp) n1153_2_2t10
private theorem n1153_3_6j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨3210178373,5662310400,by decide,by decide⟩ : ℚ) (⟨951179979,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_3_6v (by simp) n1153_3_6t10
private theorem n1153_3_7j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨951179979,1677721600,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1153_3_7v (by simp) n1153_3_7t10
private theorem n1153_2_3j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨3210178373,5662310400,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1153_3_6j10 n1153_3_7j10
private theorem n1153_1_1j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨14861437,26214400,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1153_2_2j10 n1153_2_3j10
private theorem n1153_0_0j10 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1153_1_0j10 n1153_1_1j10
private theorem n1153_0_0j4 : SpanFeatureComponent (atomOwner ⟨1153,by decide⟩) 113 (⟨97957,172800,by decide,by decide⟩ : ℚ) (⟨50160727,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1153_valid endpointValue1154_valid endpointPass1153_4
theorem atomReplay1153 : Numerics.SpanFeatureBounds (atomOwner ⟨1153,by decide⟩) (atomSpan ⟨1153,by decide⟩) (atomLeft ⟨1153,by decide⟩) (atomRight ⟨1153,by decide⟩) := by
  have hs : atomSpan ⟨1153,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1153,by decide⟩ = (⟨97957,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1153,by decide⟩ = (⟨50160727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1153_0_0j0
  · exact n1153_0_0j1
  · exact n1153_0_0j2
  · exact n1153_0_0j3
  · exact n1153_0_0j4
  · exact n1153_0_0j5
  · exact n1153_0_0j6
  · exact n1153_0_0j7
  · exact n1153_0_0j8
  · exact n1153_0_0j9
  · exact n1153_0_0j10
private theorem n1154_0_0j0 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t0
private theorem n1154_0_0j1 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t1
private theorem n1154_0_0j2 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t2
private theorem n1154_0_0j3 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t3
private theorem n1154_0_0j5 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t5
private theorem n1154_0_0j6 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1154_0_0v (fun _ => activeSpan113) n1154_0_0t6
private theorem n1154_0_0j7 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t7
private theorem n1154_0_0j8 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t8
private theorem n1154_0_0j9 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_0_0v (by simp) n1154_0_0t9
private theorem n1154_3_0j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨25682725351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_3_0v (by simp) n1154_3_0t10
private theorem n1154_3_1j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨25682725351,45298483200,by decide,by decide⟩ : ℚ) (⟨118903513,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_3_1v (by simp) n1154_3_1t10
private theorem n1154_2_0j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨118903513,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1154_3_0j10 n1154_3_1j10
private theorem n1154_2_1j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨118903513,209715200,by decide,by decide⟩ : ℚ) (⟨401312917,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_2_1v (by simp) n1154_2_1t10
private theorem n1154_1_0j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨401312917,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1154_2_0j10 n1154_2_1j10
private theorem n1154_2_2j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨401312917,707788800,by decide,by decide⟩ : ℚ) (⟨3210611977,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_2_2v (by simp) n1154_2_2t10
private theorem n1154_3_6j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨3210611977,5662310400,by decide,by decide⟩ : ℚ) (⟨25685330833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_3_6v (by simp) n1154_3_6t10
private theorem n1154_3_7j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨25685330833,45298483200,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1154_3_7v (by simp) n1154_3_7t10
private theorem n1154_2_3j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨3210611977,5662310400,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1154_3_6j10 n1154_3_7j10
private theorem n1154_1_1j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨401312917,707788800,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1154_2_2j10 n1154_2_3j10
private theorem n1154_0_0j10 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1154_1_0j10 n1154_1_1j10
private theorem n1154_0_0j4 : SpanFeatureComponent (atomOwner ⟨1154,by decide⟩) 113 (⟨50160727,88473600,by decide,by decide⟩ : ℚ) (⟨232257,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1154_valid endpointValue1155_valid endpointPass1154_4
theorem atomReplay1154 : Numerics.SpanFeatureBounds (atomOwner ⟨1154,by decide⟩) (atomSpan ⟨1154,by decide⟩) (atomLeft ⟨1154,by decide⟩) (atomRight ⟨1154,by decide⟩) := by
  have hs : atomSpan ⟨1154,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1154,by decide⟩ = (⟨50160727,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1154,by decide⟩ = (⟨232257,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1154_0_0j0
  · exact n1154_0_0j1
  · exact n1154_0_0j2
  · exact n1154_0_0j3
  · exact n1154_0_0j4
  · exact n1154_0_0j5
  · exact n1154_0_0j6
  · exact n1154_0_0j7
  · exact n1154_0_0j8
  · exact n1154_0_0j9
  · exact n1154_0_0j10
private theorem n1155_0_0j0 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t0
private theorem n1155_0_0j1 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t1
private theorem n1155_0_0j2 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t2
private theorem n1155_0_0j3 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t3
private theorem n1155_0_0j5 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t5
private theorem n1155_0_0j6 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1155_0_0v (fun _ => activeSpan113) n1155_0_0t6
private theorem n1155_0_0j7 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t7
private theorem n1155_0_0j8 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t8
private theorem n1155_0_0j9 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_0_0v (by simp) n1155_0_0t9
private theorem n1155_3_0j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨25686201743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_3_0v (by simp) n1155_3_0t10
private theorem n1155_3_1j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨25686201743,45298483200,by decide,by decide⟩ : ℚ) (⟨3210829703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_3_1v (by simp) n1155_3_1t10
private theorem n1155_2_0j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨3210829703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1155_3_0j10 n1155_3_1j10
private theorem n1155_2_1j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨3210829703,5662310400,by decide,by decide⟩ : ℚ) (⟨401367347,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_2_1v (by simp) n1155_2_1t10
private theorem n1155_1_0j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨401367347,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1155_2_0j10 n1155_2_1j10
private theorem n1155_2_2j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨401367347,707788800,by decide,by decide⟩ : ℚ) (⟨118927703,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_2_2v (by simp) n1155_2_2t10
private theorem n1155_3_6j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨118927703,209715200,by decide,by decide⟩ : ℚ) (⟨25688821049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_3_6v (by simp) n1155_3_6t10
private theorem n1155_3_7j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨25688821049,45298483200,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1155_3_7v (by simp) n1155_3_7t10
private theorem n1155_2_3j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨118927703,209715200,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1155_3_6j10 n1155_3_7j10
private theorem n1155_1_1j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨401367347,707788800,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1155_2_2j10 n1155_2_3j10
private theorem n1155_0_0j10 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1155_1_0j10 n1155_1_1j10
private theorem n1155_0_0j4 : SpanFeatureComponent (atomOwner ⟨1155,by decide⟩) 113 (⟨232257,409600,by decide,by decide⟩ : ℚ) (⟨50174333,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1155_valid endpointValue1156_valid endpointPass1155_4
theorem atomReplay1155 : Numerics.SpanFeatureBounds (atomOwner ⟨1155,by decide⟩) (atomSpan ⟨1155,by decide⟩) (atomLeft ⟨1155,by decide⟩) (atomRight ⟨1155,by decide⟩) := by
  have hs : atomSpan ⟨1155,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1155,by decide⟩ = (⟨232257,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1155,by decide⟩ = (⟨50174333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1155_0_0j0
  · exact n1155_0_0j1
  · exact n1155_0_0j2
  · exact n1155_0_0j3
  · exact n1155_0_0j4
  · exact n1155_0_0j5
  · exact n1155_0_0j6
  · exact n1155_0_0j7
  · exact n1155_0_0j8
  · exact n1155_0_0j9
  · exact n1155_0_0j10
private theorem n1156_0_0j0 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t0
private theorem n1156_0_0j1 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t1
private theorem n1156_0_0j2 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t2
private theorem n1156_0_0j3 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t3
private theorem n1156_0_0j5 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t5
private theorem n1156_0_0j6 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1156_0_0v (fun _ => activeSpan113) n1156_0_0t6
private theorem n1156_0_0j7 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t7
private theorem n1156_0_0j8 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t8
private theorem n1156_0_0j9 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_0_0v (by simp) n1156_0_0t9
private theorem n1156_3_0j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨951470229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_3_0v (by simp) n1156_3_0t10
private theorem n1156_3_1j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨951470229,1677721600,by decide,by decide⟩ : ℚ) (⟨3211266763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_3_1v (by simp) n1156_3_1t10
private theorem n1156_2_0j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨3211266763,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1156_3_0j10 n1156_3_1j10
private theorem n1156_2_1j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨3211266763,5662310400,by decide,by decide⟩ : ℚ) (⟨14867483,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_2_1v (by simp) n1156_2_1t10
private theorem n1156_1_0j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨14867483,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1156_2_0j10 n1156_2_1j10
private theorem n1156_2_2j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨14867483,26214400,by decide,by decide⟩ : ℚ) (⟨3211486001,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_2_2v (by simp) n1156_2_2t10
private theorem n1156_3_6j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨3211486001,5662310400,by decide,by decide⟩ : ℚ) (⟨951567667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_3_6v (by simp) n1156_3_6t10
private theorem n1156_3_7j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨951567667,1677721600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1156_3_7v (by simp) n1156_3_7t10
private theorem n1156_2_3j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨3211486001,5662310400,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1156_3_6j10 n1156_3_7j10
private theorem n1156_1_1j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨14867483,26214400,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1156_2_2j10 n1156_2_3j10
private theorem n1156_0_0j10 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1156_1_0j10 n1156_1_1j10
private theorem n1156_0_0j4 : SpanFeatureComponent (atomOwner ⟨1156,by decide⟩) 113 (⟨50174333,88473600,by decide,by decide⟩ : ℚ) (⟨784081,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1156_valid endpointValue1157_valid endpointPass1156_4
theorem atomReplay1156 : Numerics.SpanFeatureBounds (atomOwner ⟨1156,by decide⟩) (atomSpan ⟨1156,by decide⟩) (atomLeft ⟨1156,by decide⟩) (atomRight ⟨1156,by decide⟩) := by
  have hs : atomSpan ⟨1156,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1156,by decide⟩ = (⟨50174333,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1156,by decide⟩ = (⟨784081,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1156_0_0j0
  · exact n1156_0_0j1
  · exact n1156_0_0j2
  · exact n1156_0_0j3
  · exact n1156_0_0j4
  · exact n1156_0_0j5
  · exact n1156_0_0j6
  · exact n1156_0_0j7
  · exact n1156_0_0j8
  · exact n1156_0_0j9
  · exact n1156_0_0j10
private theorem n1157_0_0j0 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t0
private theorem n1157_0_0j1 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t1
private theorem n1157_0_0j2 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t2
private theorem n1157_0_0j3 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t3
private theorem n1157_0_0j5 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t5
private theorem n1157_0_0j6 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1157_0_0v (fun _ => activeSpan113) n1157_0_0t6
private theorem n1157_0_0j7 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t7
private theorem n1157_0_0j8 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t8
private theorem n1157_0_0j9 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_0_0v (by simp) n1157_0_0t9
private theorem n1157_3_0j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨25693205599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_3_0v (by simp) n1157_3_0t10
private theorem n1157_3_1j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨25693205599,45298483200,by decide,by decide⟩ : ℚ) (⟨118952061,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_3_1v (by simp) n1157_3_1t10
private theorem n1157_2_0j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨118952061,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1157_3_0j10 n1157_3_1j10
private theorem n1157_2_1j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨118952061,209715200,by decide,by decide⟩ : ℚ) (⟨401476951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_2_1v (by simp) n1157_2_1t10
private theorem n1157_1_0j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨401476951,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1157_2_0j10 n1157_2_1j10
private theorem n1157_2_2j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨401476951,707788800,by decide,by decide⟩ : ℚ) (⟨3211925653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_2_2v (by simp) n1157_2_2t10
private theorem n1157_3_6j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨3211925653,5662310400,by decide,by decide⟩ : ℚ) (⟨25695845641,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_3_6v (by simp) n1157_3_6t10
private theorem n1157_3_7j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨25695845641,45298483200,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1157_3_7v (by simp) n1157_3_7t10
private theorem n1157_2_3j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨3211925653,5662310400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1157_3_6j10 n1157_3_7j10
private theorem n1157_1_1j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨401476951,707788800,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1157_2_2j10 n1157_2_3j10
private theorem n1157_0_0j10 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1157_1_0j10 n1157_1_1j10
private theorem n1157_0_0j4 : SpanFeatureComponent (atomOwner ⟨1157,by decide⟩) 113 (⟨784081,1382400,by decide,by decide⟩ : ℚ) (⟨1858817,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1157_valid endpointValue1158_valid endpointPass1157_4
theorem atomReplay1157 : Numerics.SpanFeatureBounds (atomOwner ⟨1157,by decide⟩) (atomSpan ⟨1157,by decide⟩) (atomLeft ⟨1157,by decide⟩) (atomRight ⟨1157,by decide⟩) := by
  have hs : atomSpan ⟨1157,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1157,by decide⟩ = (⟨784081,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1157,by decide⟩ = (⟨1858817,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1157_0_0j0
  · exact n1157_0_0j1
  · exact n1157_0_0j2
  · exact n1157_0_0j3
  · exact n1157_0_0j4
  · exact n1157_0_0j5
  · exact n1157_0_0j6
  · exact n1157_0_0j7
  · exact n1157_0_0j8
  · exact n1157_0_0j9
  · exact n1157_0_0j10
private theorem n1158_0_0j0 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t0
private theorem n1158_0_0j1 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t1
private theorem n1158_0_0j2 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t2
private theorem n1158_0_0j3 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t3
private theorem n1158_0_0j5 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t5
private theorem n1158_0_0j6 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1158_0_0v (fun _ => activeSpan113) n1158_0_0t6
private theorem n1158_0_0j7 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t7
private theorem n1158_0_0j8 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t8
private theorem n1158_0_0j9 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_0_0v (by simp) n1158_0_0t9
private theorem n1158_3_0j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨25696726919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_3_0v (by simp) n1158_3_0t10
private theorem n1158_3_1j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨25696726919,45298483200,by decide,by decide⟩ : ℚ) (⟨3212145971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_3_1v (by simp) n1158_3_1t10
private theorem n1158_2_0j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨3212145971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1158_3_0j10 n1158_3_1j10
private theorem n1158_2_1j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨3212145971,5662310400,by decide,by decide⟩ : ℚ) (⟨401532029,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_2_1v (by simp) n1158_2_1t10
private theorem n1158_1_0j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨401532029,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1158_2_0j10 n1158_2_1j10
private theorem n1158_2_2j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨401532029,707788800,by decide,by decide⟩ : ℚ) (⟨118976539,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_2_2v (by simp) n1158_2_2t10
private theorem n1158_3_6j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨118976539,209715200,by decide,by decide⟩ : ℚ) (⟨25699373873,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_3_6v (by simp) n1158_3_6t10
private theorem n1158_3_7j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨25699373873,45298483200,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1158_3_7v (by simp) n1158_3_7t10
private theorem n1158_2_3j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨118976539,209715200,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1158_3_6j10 n1158_3_7j10
private theorem n1158_1_1j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨401532029,707788800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1158_2_2j10 n1158_2_3j10
private theorem n1158_0_0j10 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1158_1_0j10 n1158_1_1j10
private theorem n1158_0_0j4 : SpanFeatureComponent (atomOwner ⟨1158,by decide⟩) 113 (⟨1858817,3276800,by decide,by decide⟩ : ℚ) (⟨6274369,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1158_valid endpointValue1159_valid endpointPass1158_4
theorem atomReplay1158 : Numerics.SpanFeatureBounds (atomOwner ⟨1158,by decide⟩) (atomSpan ⟨1158,by decide⟩) (atomLeft ⟨1158,by decide⟩) (atomRight ⟨1158,by decide⟩) := by
  have hs : atomSpan ⟨1158,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1158,by decide⟩ = (⟨1858817,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1158,by decide⟩ = (⟨6274369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1158_0_0j0
  · exact n1158_0_0j1
  · exact n1158_0_0j2
  · exact n1158_0_0j3
  · exact n1158_0_0j4
  · exact n1158_0_0j5
  · exact n1158_0_0j6
  · exact n1158_0_0j7
  · exact n1158_0_0j8
  · exact n1158_0_0j9
  · exact n1158_0_0j10
private theorem n1159_0_0j0 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t0
private theorem n1159_0_0j1 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t1
private theorem n1159_0_0j2 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t2
private theorem n1159_0_0j3 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t3
private theorem n1159_0_0j5 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t5
private theorem n1159_0_0j6 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1159_0_0v (fun _ => activeSpan113) n1159_0_0t6
private theorem n1159_0_0j7 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t7
private theorem n1159_0_0j8 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t8
private theorem n1159_0_0j9 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_0_0v (by simp) n1159_0_0t9
private theorem n1159_3_0j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨951861373,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_3_0v (by simp) n1159_3_0t10
private theorem n1159_3_1j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨951861373,1677721600,by decide,by decide⟩ : ℚ) (⟨3212587351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_3_1v (by simp) n1159_3_1t10
private theorem n1159_2_0j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨3212587351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1159_3_0j10 n1159_3_1j10
private theorem n1159_2_1j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨3212587351,5662310400,by decide,by decide⟩ : ℚ) (⟨14873601,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_2_1v (by simp) n1159_2_1t10
private theorem n1159_1_0j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨14873601,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1159_2_0j10 n1159_2_1j10
private theorem n1159_2_2j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨14873601,26214400,by decide,by decide⟩ : ℚ) (⟨3212808317,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_2_2v (by simp) n1159_2_2t10
private theorem n1159_3_6j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨3212808317,5662310400,by decide,by decide⟩ : ℚ) (⟨951959579,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_3_6v (by simp) n1159_3_6t10
private theorem n1159_3_7j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨951959579,1677721600,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1159_3_7v (by simp) n1159_3_7t10
private theorem n1159_2_3j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨3212808317,5662310400,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1159_3_6j10 n1159_3_7j10
private theorem n1159_1_1j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨14873601,26214400,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1159_2_2j10 n1159_2_3j10
private theorem n1159_0_0j10 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1159_1_0j10 n1159_1_1j10
private theorem n1159_0_0j4 : SpanFeatureComponent (atomOwner ⟨1159,by decide⟩) 113 (⟨6274369,11059200,by decide,by decide⟩ : ℚ) (⟨50201857,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1159_valid endpointValue1160_valid endpointPass1159_4
theorem atomReplay1159 : Numerics.SpanFeatureBounds (atomOwner ⟨1159,by decide⟩) (atomSpan ⟨1159,by decide⟩) (atomLeft ⟨1159,by decide⟩) (atomRight ⟨1159,by decide⟩) := by
  have hs : atomSpan ⟨1159,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1159,by decide⟩ = (⟨6274369,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1159,by decide⟩ = (⟨50201857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1159_0_0j0
  · exact n1159_0_0j1
  · exact n1159_0_0j2
  · exact n1159_0_0j3
  · exact n1159_0_0j4
  · exact n1159_0_0j5
  · exact n1159_0_0j6
  · exact n1159_0_0j7
  · exact n1159_0_0j8
  · exact n1159_0_0j9
  · exact n1159_0_0j10
private theorem n1160_0_0j0 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t0
private theorem n1160_0_0j1 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t1
private theorem n1160_0_0j2 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t2
private theorem n1160_0_0j3 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t3
private theorem n1160_0_0j5 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t5
private theorem n1160_0_0j6 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1160_0_0v (fun _ => activeSpan113) n1160_0_0t6
private theorem n1160_0_0j7 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t7
private theorem n1160_0_0j8 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t8
private theorem n1160_0_0j9 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_0_0v (by simp) n1160_0_0t9
private theorem n1160_3_0j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨25703792983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_3_0v (by simp) n1160_3_0t10
private theorem n1160_3_1j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨25703792983,45298483200,by decide,by decide⟩ : ℚ) (⟨119001089,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_3_1v (by simp) n1160_3_1t10
private theorem n1160_2_0j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨119001089,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1160_3_0j10 n1160_3_1j10
private theorem n1160_2_1j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨119001089,209715200,by decide,by decide⟩ : ℚ) (⟨401642497,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_2_1v (by simp) n1160_2_1t10
private theorem n1160_1_0j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨401642497,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1160_2_0j10 n1160_2_1j10
private theorem n1160_2_2j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨401642497,707788800,by decide,by decide⟩ : ℚ) (⟨3213250561,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_2_2v (by simp) n1160_2_2t10
private theorem n1160_3_6j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨3213250561,5662310400,by decide,by decide⟩ : ℚ) (⟨25706446849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_3_6v (by simp) n1160_3_6t10
private theorem n1160_3_7j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨25706446849,45298483200,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1160_3_7v (by simp) n1160_3_7t10
private theorem n1160_2_3j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨3213250561,5662310400,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1160_3_6j10 n1160_3_7j10
private theorem n1160_1_1j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨401642497,707788800,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1160_2_2j10 n1160_2_3j10
private theorem n1160_0_0j10 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1160_1_0j10 n1160_1_1j10
private theorem n1160_0_0j4 : SpanFeatureComponent (atomOwner ⟨1160,by decide⟩) 113 (⟨50201857,88473600,by decide,by decide⟩ : ℚ) (⟨227,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1160_valid endpointValue1161_valid endpointPass1160_4
theorem atomReplay1160 : Numerics.SpanFeatureBounds (atomOwner ⟨1160,by decide⟩) (atomSpan ⟨1160,by decide⟩) (atomLeft ⟨1160,by decide⟩) (atomRight ⟨1160,by decide⟩) := by
  have hs : atomSpan ⟨1160,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1160,by decide⟩ = (⟨50201857,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1160,by decide⟩ = (⟨227,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1160_0_0j0
  · exact n1160_0_0j1
  · exact n1160_0_0j2
  · exact n1160_0_0j3
  · exact n1160_0_0j4
  · exact n1160_0_0j5
  · exact n1160_0_0j6
  · exact n1160_0_0j7
  · exact n1160_0_0j8
  · exact n1160_0_0j9
  · exact n1160_0_0j10
private theorem n1161_0_0j0 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t0
private theorem n1161_0_0j1 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t1
private theorem n1161_0_0j2 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t2
private theorem n1161_0_0j3 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t3
private theorem n1161_0_0j5 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t5
private theorem n1161_0_0j6 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1161_0_0v (fun _ => activeSpan113) n1161_0_0t6
private theorem n1161_0_0j7 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t7
private theorem n1161_0_0j8 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t8
private theorem n1161_0_0j9 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_0_0v (by simp) n1161_0_0t9
private theorem n1161_3_0j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨25707331583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_3_0v (by simp) n1161_3_0t10
private theorem n1161_3_1j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨25707331583,45298483200,by decide,by decide⟩ : ℚ) (⟨3213471743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_3_1v (by simp) n1161_3_1t10
private theorem n1161_2_0j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨3213471743,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1161_3_0j10 n1161_3_1j10
private theorem n1161_2_1j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨3213471743,5662310400,by decide,by decide⟩ : ℚ) (⟨401697791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_2_1v (by simp) n1161_2_1t10
private theorem n1161_1_0j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨401697791,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1161_2_0j10 n1161_2_1j10
private theorem n1161_2_2j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨401697791,707788800,by decide,by decide⟩ : ℚ) (⟨119025663,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_2_2v (by simp) n1161_2_2t10
private theorem n1161_3_6j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨119025663,209715200,by decide,by decide⟩ : ℚ) (⟨25709985449,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_3_6v (by simp) n1161_3_6t10
private theorem n1161_3_7j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨25709985449,45298483200,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1161_3_7v (by simp) n1161_3_7t10
private theorem n1161_2_3j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨119025663,209715200,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1161_3_6j10 n1161_3_7j10
private theorem n1161_1_1j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨401697791,707788800,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1161_2_2j10 n1161_2_3j10
private theorem n1161_0_0j10 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1161_1_0j10 n1161_1_1j10
private theorem n1161_0_0j4 : SpanFeatureComponent (atomOwner ⟨1161,by decide⟩) 113 (⟨227,400,by decide,by decide⟩ : ℚ) (⟨50215679,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1161_valid endpointValue1162_valid endpointPass1161_4
theorem atomReplay1161 : Numerics.SpanFeatureBounds (atomOwner ⟨1161,by decide⟩) (atomSpan ⟨1161,by decide⟩) (atomLeft ⟨1161,by decide⟩) (atomRight ⟨1161,by decide⟩) := by
  have hs : atomSpan ⟨1161,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1161,by decide⟩ = (⟨227,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1161,by decide⟩ = (⟨50215679,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1161_0_0j0
  · exact n1161_0_0j1
  · exact n1161_0_0j2
  · exact n1161_0_0j3
  · exact n1161_0_0j4
  · exact n1161_0_0j5
  · exact n1161_0_0j6
  · exact n1161_0_0j7
  · exact n1161_0_0j8
  · exact n1161_0_0j9
  · exact n1161_0_0j10
private theorem n1162_0_0j0 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t0
private theorem n1162_0_0j1 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t1
private theorem n1162_0_0j2 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t2
private theorem n1162_0_0j3 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t3
private theorem n1162_0_0j5 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t5
private theorem n1162_0_0j6 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1162_0_0v (fun _ => activeSpan113) n1162_0_0t6
private theorem n1162_0_0j7 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t7
private theorem n1162_0_0j8 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t8
private theorem n1162_0_0j9 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_0_0v (by simp) n1162_0_0t9
private theorem n1162_3_0j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨952254437,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_3_0v (by simp) n1162_3_0t10
private theorem n1162_3_1j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨952254437,1677721600,by decide,by decide⟩ : ℚ) (⟨3213913987,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_3_1v (by simp) n1162_3_1t10
private theorem n1162_2_0j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨3213913987,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1162_3_0j10 n1162_3_1j10
private theorem n1162_2_1j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨3213913987,5662310400,by decide,by decide⟩ : ℚ) (⟨14879743,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_2_1v (by simp) n1162_2_1t10
private theorem n1162_1_0j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨14879743,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1162_2_0j10 n1162_2_1j10
private theorem n1162_2_2j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨14879743,26214400,by decide,by decide⟩ : ℚ) (⟨3214134953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_2_2v (by simp) n1162_2_2t10
private theorem n1162_3_6j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨3214134953,5662310400,by decide,by decide⟩ : ℚ) (⟨952352643,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_3_6v (by simp) n1162_3_6t10
private theorem n1162_3_7j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨952352643,1677721600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1162_3_7v (by simp) n1162_3_7t10
private theorem n1162_2_3j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨3214134953,5662310400,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1162_3_6j10 n1162_3_7j10
private theorem n1162_1_1j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨14879743,26214400,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1162_2_2j10 n1162_2_3j10
private theorem n1162_0_0j10 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1162_1_0j10 n1162_1_1j10
private theorem n1162_0_0j4 : SpanFeatureComponent (atomOwner ⟨1162,by decide⟩) 113 (⟨50215679,88473600,by decide,by decide⟩ : ℚ) (⟨6277823,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1162_valid endpointValue1163_valid endpointPass1162_4
theorem atomReplay1162 : Numerics.SpanFeatureBounds (atomOwner ⟨1162,by decide⟩) (atomSpan ⟨1162,by decide⟩) (atomLeft ⟨1162,by decide⟩) (atomRight ⟨1162,by decide⟩) := by
  have hs : atomSpan ⟨1162,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1162,by decide⟩ = (⟨50215679,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1162,by decide⟩ = (⟨6277823,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1162_0_0j0
  · exact n1162_0_0j1
  · exact n1162_0_0j2
  · exact n1162_0_0j3
  · exact n1162_0_0j4
  · exact n1162_0_0j5
  · exact n1162_0_0j6
  · exact n1162_0_0j7
  · exact n1162_0_0j8
  · exact n1162_0_0j9
  · exact n1162_0_0j10
private theorem n1163_0_0j0 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t0
private theorem n1163_0_0j1 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t1
private theorem n1163_0_0j2 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t2
private theorem n1163_0_0j3 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t3
private theorem n1163_0_0j5 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t5
private theorem n1163_0_0j6 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1163_0_0v (fun _ => activeSpan113) n1163_0_0t6
private theorem n1163_0_0j7 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t7
private theorem n1163_0_0j8 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t8
private theorem n1163_0_0j9 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_0_0v (by simp) n1163_0_0t9
private theorem n1163_3_0j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨25714404559,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_3_0v (by simp) n1163_3_0t10
private theorem n1163_3_1j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨25714404559,45298483200,by decide,by decide⟩ : ℚ) (⟨119050213,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_3_1v (by simp) n1163_3_1t10
private theorem n1163_2_0j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨119050213,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1163_3_0j10 n1163_3_1j10
private theorem n1163_2_1j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨119050213,209715200,by decide,by decide⟩ : ℚ) (⟨401808259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_2_1v (by simp) n1163_2_1t10
private theorem n1163_1_0j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨401808259,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1163_2_0j10 n1163_2_1j10
private theorem n1163_2_2j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨401808259,707788800,by decide,by decide⟩ : ℚ) (⟨3214576333,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_2_2v (by simp) n1163_2_2t10
private theorem n1163_3_6j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨3214576333,5662310400,by decide,by decide⟩ : ℚ) (⟨25717051513,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_3_6v (by simp) n1163_3_6t10
private theorem n1163_3_7j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨25717051513,45298483200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1163_3_7v (by simp) n1163_3_7t10
private theorem n1163_2_3j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨3214576333,5662310400,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1163_3_6j10 n1163_3_7j10
private theorem n1163_1_1j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨401808259,707788800,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1163_2_2j10 n1163_2_3j10
private theorem n1163_0_0j10 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1163_1_0j10 n1163_1_1j10
private theorem n1163_0_0j4 : SpanFeatureComponent (atomOwner ⟨1163,by decide⟩) 113 (⟨6277823,11059200,by decide,by decide⟩ : ℚ) (⟨1860351,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1163_valid endpointValue1164_valid endpointPass1163_4
theorem atomReplay1163 : Numerics.SpanFeatureBounds (atomOwner ⟨1163,by decide⟩) (atomSpan ⟨1163,by decide⟩) (atomLeft ⟨1163,by decide⟩) (atomRight ⟨1163,by decide⟩) := by
  have hs : atomSpan ⟨1163,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1163,by decide⟩ = (⟨6277823,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1163,by decide⟩ = (⟨1860351,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1163_0_0j0
  · exact n1163_0_0j1
  · exact n1163_0_0j2
  · exact n1163_0_0j3
  · exact n1163_0_0j4
  · exact n1163_0_0j5
  · exact n1163_0_0j6
  · exact n1163_0_0j7
  · exact n1163_0_0j8
  · exact n1163_0_0j9
  · exact n1163_0_0j10
private theorem n1164_0_0j0 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t0
private theorem n1164_0_0j1 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t1
private theorem n1164_0_0j2 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t2
private theorem n1164_0_0j3 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t3
private theorem n1164_0_0j5 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t5
private theorem n1164_0_0j6 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1164_0_0v (fun _ => activeSpan113) n1164_0_0t6
private theorem n1164_0_0j7 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t7
private theorem n1164_0_0j8 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t8
private theorem n1164_0_0j9 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_0_0v (by simp) n1164_0_0t9
private theorem n1164_3_0j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨25717932791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_3_0v (by simp) n1164_3_0t10
private theorem n1164_3_1j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨25717932791,45298483200,by decide,by decide⟩ : ℚ) (⟨3214796651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_3_1v (by simp) n1164_3_1t10
private theorem n1164_2_0j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨3214796651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1164_3_0j10 n1164_3_1j10
private theorem n1164_2_1j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨3214796651,5662310400,by decide,by decide⟩ : ℚ) (⟨401863337,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_2_1v (by simp) n1164_2_1t10
private theorem n1164_1_0j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨401863337,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1164_2_0j10 n1164_2_1j10
private theorem n1164_2_2j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨401863337,707788800,by decide,by decide⟩ : ℚ) (⟨119074691,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_2_2v (by simp) n1164_2_2t10
private theorem n1164_3_6j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨119074691,209715200,by decide,by decide⟩ : ℚ) (⟨25720572833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_3_6v (by simp) n1164_3_6t10
private theorem n1164_3_7j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨25720572833,45298483200,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1164_3_7v (by simp) n1164_3_7t10
private theorem n1164_2_3j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨119074691,209715200,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1164_3_6j10 n1164_3_7j10
private theorem n1164_1_1j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨401863337,707788800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1164_2_2j10 n1164_2_3j10
private theorem n1164_0_0j10 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1164_1_0j10 n1164_1_1j10
private theorem n1164_0_0j4 : SpanFeatureComponent (atomOwner ⟨1164,by decide⟩) 113 (⟨1860351,3276800,by decide,by decide⟩ : ℚ) (⟨784943,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1164_valid endpointValue1165_valid endpointPass1164_4
theorem atomReplay1164 : Numerics.SpanFeatureBounds (atomOwner ⟨1164,by decide⟩) (atomSpan ⟨1164,by decide⟩) (atomLeft ⟨1164,by decide⟩) (atomRight ⟨1164,by decide⟩) := by
  have hs : atomSpan ⟨1164,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1164,by decide⟩ = (⟨1860351,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1164,by decide⟩ = (⟨784943,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1164_0_0j0
  · exact n1164_0_0j1
  · exact n1164_0_0j2
  · exact n1164_0_0j3
  · exact n1164_0_0j4
  · exact n1164_0_0j5
  · exact n1164_0_0j6
  · exact n1164_0_0j7
  · exact n1164_0_0j8
  · exact n1164_0_0j9
  · exact n1164_0_0j10
private theorem n1165_0_0j0 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t0
private theorem n1165_0_0j1 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t1
private theorem n1165_0_0j2 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t2
private theorem n1165_0_0j3 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t3
private theorem n1165_0_0j5 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t5
private theorem n1165_0_0j6 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1165_0_0v (fun _ => activeSpan113) n1165_0_0t6
private theorem n1165_0_0j7 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t7
private theorem n1165_0_0j8 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t8
private theorem n1165_0_0j9 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_0_0v (by simp) n1165_0_0t9
private theorem n1165_3_0j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨952646349,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_3_0v (by simp) n1165_3_0t10
private theorem n1165_3_1j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨952646349,1677721600,by decide,by decide⟩ : ℚ) (⟨3215236303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_3_1v (by simp) n1165_3_1t10
private theorem n1165_2_0j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨3215236303,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1165_3_0j10 n1165_3_1j10
private theorem n1165_2_1j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨3215236303,5662310400,by decide,by decide⟩ : ℚ) (⟨14885861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_2_1v (by simp) n1165_2_1t10
private theorem n1165_1_0j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨14885861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1165_2_0j10 n1165_2_1j10
private theorem n1165_2_2j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨14885861,26214400,by decide,by decide⟩ : ℚ) (⟨3215455541,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_2_2v (by simp) n1165_2_2t10
private theorem n1165_3_6j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨3215455541,5662310400,by decide,by decide⟩ : ℚ) (⟨952743787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_3_6v (by simp) n1165_3_6t10
private theorem n1165_3_7j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨952743787,1677721600,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1165_3_7v (by simp) n1165_3_7t10
private theorem n1165_2_3j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨3215455541,5662310400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1165_3_6j10 n1165_3_7j10
private theorem n1165_1_1j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨14885861,26214400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1165_2_2j10 n1165_2_3j10
private theorem n1165_0_0j10 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1165_1_0j10 n1165_1_1j10
private theorem n1165_0_0j4 : SpanFeatureComponent (atomOwner ⟨1165,by decide⟩) 113 (⟨784943,1382400,by decide,by decide⟩ : ℚ) (⟨50243203,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1165_valid endpointValue1166_valid endpointPass1165_4
theorem atomReplay1165 : Numerics.SpanFeatureBounds (atomOwner ⟨1165,by decide⟩) (atomSpan ⟨1165,by decide⟩) (atomLeft ⟨1165,by decide⟩) (atomRight ⟨1165,by decide⟩) := by
  have hs : atomSpan ⟨1165,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1165,by decide⟩ = (⟨784943,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1165,by decide⟩ = (⟨50243203,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1165_0_0j0
  · exact n1165_0_0j1
  · exact n1165_0_0j2
  · exact n1165_0_0j3
  · exact n1165_0_0j4
  · exact n1165_0_0j5
  · exact n1165_0_0j6
  · exact n1165_0_0j7
  · exact n1165_0_0j8
  · exact n1165_0_0j9
  · exact n1165_0_0j10
private theorem n1166_0_0j0 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t0
private theorem n1166_0_0j1 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t1
private theorem n1166_0_0j2 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t2
private theorem n1166_0_0j3 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t3
private theorem n1166_0_0j5 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t5
private theorem n1166_0_0j6 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1166_0_0v (fun _ => activeSpan113) n1166_0_0t6
private theorem n1166_0_0j7 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t7
private theorem n1166_0_0j8 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t8
private theorem n1166_0_0j9 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_0_0v (by simp) n1166_0_0t9
private theorem n1166_3_0j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨25724957383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_3_0v (by simp) n1166_3_0t10
private theorem n1166_3_1j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨25724957383,45298483200,by decide,by decide⟩ : ℚ) (⟨119099049,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_3_1v (by simp) n1166_3_1t10
private theorem n1166_2_0j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨119099049,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1166_3_0j10 n1166_3_1j10
private theorem n1166_2_1j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨119099049,209715200,by decide,by decide⟩ : ℚ) (⟨401972941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_2_1v (by simp) n1166_2_1t10
private theorem n1166_1_0j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨401972941,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1166_2_0j10 n1166_2_1j10
private theorem n1166_2_2j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨401972941,707788800,by decide,by decide⟩ : ℚ) (⟨3215892601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_2_2v (by simp) n1166_2_2t10
private theorem n1166_3_6j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨3215892601,5662310400,by decide,by decide⟩ : ℚ) (⟨25727576689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_3_6v (by simp) n1166_3_6t10
private theorem n1166_3_7j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨25727576689,45298483200,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1166_3_7v (by simp) n1166_3_7t10
private theorem n1166_2_3j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨3215892601,5662310400,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1166_3_6j10 n1166_3_7j10
private theorem n1166_1_1j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨401972941,707788800,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1166_2_2j10 n1166_2_3j10
private theorem n1166_0_0j10 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1166_1_0j10 n1166_1_1j10
private theorem n1166_0_0j4 : SpanFeatureComponent (atomOwner ⟨1166,by decide⟩) 113 (⟨50243203,88473600,by decide,by decide⟩ : ℚ) (⟨232639,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1166_valid endpointValue1167_valid endpointPass1166_4
theorem atomReplay1166 : Numerics.SpanFeatureBounds (atomOwner ⟨1166,by decide⟩) (atomSpan ⟨1166,by decide⟩) (atomLeft ⟨1166,by decide⟩) (atomRight ⟨1166,by decide⟩) := by
  have hs : atomSpan ⟨1166,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1166,by decide⟩ = (⟨50243203,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1166,by decide⟩ = (⟨232639,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1166_0_0j0
  · exact n1166_0_0j1
  · exact n1166_0_0j2
  · exact n1166_0_0j3
  · exact n1166_0_0j4
  · exact n1166_0_0j5
  · exact n1166_0_0j6
  · exact n1166_0_0j7
  · exact n1166_0_0j8
  · exact n1166_0_0j9
  · exact n1166_0_0j10
private theorem n1167_0_0j0 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t0
private theorem n1167_0_0j1 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t1
private theorem n1167_0_0j2 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t2
private theorem n1167_0_0j3 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t3
private theorem n1167_0_0j5 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t5
private theorem n1167_0_0j6 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1167_0_0v (fun _ => activeSpan113) n1167_0_0t6
private theorem n1167_0_0j7 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t7
private theorem n1167_0_0j8 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t8
private theorem n1167_0_0j9 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_0_0v (by simp) n1167_0_0t9
private theorem n1167_3_0j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨25728447599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_3_0v (by simp) n1167_3_0t10
private theorem n1167_3_1j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨25728447599,45298483200,by decide,by decide⟩ : ℚ) (⟨3216110327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_3_1v (by simp) n1167_3_1t10
private theorem n1167_2_0j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨3216110327,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1167_3_0j10 n1167_3_1j10
private theorem n1167_2_1j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨3216110327,5662310400,by decide,by decide⟩ : ℚ) (⟨402027371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_2_1v (by simp) n1167_2_1t10
private theorem n1167_1_0j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨402027371,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1167_2_0j10 n1167_2_1j10
private theorem n1167_2_2j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨402027371,707788800,by decide,by decide⟩ : ℚ) (⟨119123239,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_2_2v (by simp) n1167_2_2t10
private theorem n1167_3_6j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨119123239,209715200,by decide,by decide⟩ : ℚ) (⟨25731053081,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_3_6v (by simp) n1167_3_6t10
private theorem n1167_3_7j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨25731053081,45298483200,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1167_3_7v (by simp) n1167_3_7t10
private theorem n1167_2_3j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨119123239,209715200,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1167_3_6j10 n1167_3_7j10
private theorem n1167_1_1j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨402027371,707788800,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1167_2_2j10 n1167_2_3j10
private theorem n1167_0_0j10 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1167_1_0j10 n1167_1_1j10
private theorem n1167_0_0j4 : SpanFeatureComponent (atomOwner ⟨1167,by decide⟩) 113 (⟨232639,409600,by decide,by decide⟩ : ℚ) (⟨50256809,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1167_valid endpointValue1168_valid endpointPass1167_4
theorem atomReplay1167 : Numerics.SpanFeatureBounds (atomOwner ⟨1167,by decide⟩) (atomSpan ⟨1167,by decide⟩) (atomLeft ⟨1167,by decide⟩) (atomRight ⟨1167,by decide⟩) := by
  have hs : atomSpan ⟨1167,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1167,by decide⟩ = (⟨232639,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1167,by decide⟩ = (⟨50256809,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1167_0_0j0
  · exact n1167_0_0j1
  · exact n1167_0_0j2
  · exact n1167_0_0j3
  · exact n1167_0_0j4
  · exact n1167_0_0j5
  · exact n1167_0_0j6
  · exact n1167_0_0j7
  · exact n1167_0_0j8
  · exact n1167_0_0j9
  · exact n1167_0_0j10
private theorem n1168_0_0j0 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t0
private theorem n1168_0_0j1 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t1
private theorem n1168_0_0j2 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t2
private theorem n1168_0_0j3 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t3
private theorem n1168_0_0j5 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t5
private theorem n1168_0_0j6 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1168_0_0v (fun _ => activeSpan113) n1168_0_0t6
private theorem n1168_0_0j7 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t7
private theorem n1168_0_0j8 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t8
private theorem n1168_0_0j9 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_0_0v (by simp) n1168_0_0t9
private theorem n1168_3_0j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨953034037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_3_0v (by simp) n1168_3_0t10
private theorem n1168_3_1j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨953034037,1677721600,by decide,by decide⟩ : ℚ) (⟨3216543931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_3_1v (by simp) n1168_3_1t10
private theorem n1168_2_0j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨3216543931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1168_3_0j10 n1168_3_1j10
private theorem n1168_2_1j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨3216543931,5662310400,by decide,by decide⟩ : ℚ) (⟨14891907,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_2_1v (by simp) n1168_2_1t10
private theorem n1168_1_0j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨14891907,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1168_2_0j10 n1168_2_1j10
private theorem n1168_2_2j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨14891907,26214400,by decide,by decide⟩ : ℚ) (⟨3216759713,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_2_2v (by simp) n1168_2_2t10
private theorem n1168_3_6j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨3216759713,5662310400,by decide,by decide⟩ : ℚ) (⟨953129939,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_3_6v (by simp) n1168_3_6t10
private theorem n1168_3_7j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨953129939,1677721600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1168_3_7v (by simp) n1168_3_7t10
private theorem n1168_2_3j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨3216759713,5662310400,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1168_3_6j10 n1168_3_7j10
private theorem n1168_1_1j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨14891907,26214400,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1168_2_2j10 n1168_2_3j10
private theorem n1168_0_0j10 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1168_1_0j10 n1168_1_1j10
private theorem n1168_0_0j4 : SpanFeatureComponent (atomOwner ⟨1168,by decide⟩) 113 (⟨50256809,88473600,by decide,by decide⟩ : ℚ) (⟨98171,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1168_valid endpointValue1169_valid endpointPass1168_4
theorem atomReplay1168 : Numerics.SpanFeatureBounds (atomOwner ⟨1168,by decide⟩) (atomSpan ⟨1168,by decide⟩) (atomLeft ⟨1168,by decide⟩) (atomRight ⟨1168,by decide⟩) := by
  have hs : atomSpan ⟨1168,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1168,by decide⟩ = (⟨50256809,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1168,by decide⟩ = (⟨98171,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1168_0_0j0
  · exact n1168_0_0j1
  · exact n1168_0_0j2
  · exact n1168_0_0j3
  · exact n1168_0_0j4
  · exact n1168_0_0j5
  · exact n1168_0_0j6
  · exact n1168_0_0j7
  · exact n1168_0_0j8
  · exact n1168_0_0j9
  · exact n1168_0_0j10
private theorem n1169_0_0j0 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t0
private theorem n1169_0_0j1 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t1
private theorem n1169_0_0j2 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t2
private theorem n1169_0_0j3 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t3
private theorem n1169_0_0j5 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t5
private theorem n1169_0_0j6 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1169_0_0v (fun _ => activeSpan113) n1169_0_0t6
private theorem n1169_0_0j7 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t7
private theorem n1169_0_0j8 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t8
private theorem n1169_0_0j9 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_0_0v (by simp) n1169_0_0t9
private theorem n1169_3_0j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨25735368511,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_3_0v (by simp) n1169_3_0t10
private theorem n1169_3_1j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨25735368511,45298483200,by decide,by decide⟩ : ℚ) (⟨119147213,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_3_1v (by simp) n1169_3_1t10
private theorem n1169_2_0j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨119147213,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1169_3_0j10 n1169_3_1j10
private theorem n1169_2_1j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨119147213,209715200,by decide,by decide⟩ : ℚ) (⟨402135247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_2_1v (by simp) n1169_2_1t10
private theorem n1169_1_0j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨402135247,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1169_2_0j10 n1169_2_1j10
private theorem n1169_2_2j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨402135247,707788800,by decide,by decide⟩ : ℚ) (⟨3217188997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_2_2v (by simp) n1169_2_2t10
private theorem n1169_3_6j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨3217188997,5662310400,by decide,by decide⟩ : ℚ) (⟨25737939433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_3_6v (by simp) n1169_3_6t10
private theorem n1169_3_7j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨25737939433,45298483200,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1169_3_7v (by simp) n1169_3_7t10
private theorem n1169_2_3j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨3217188997,5662310400,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1169_3_6j10 n1169_3_7j10
private theorem n1169_1_1j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨402135247,707788800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1169_2_2j10 n1169_2_3j10
private theorem n1169_0_0j10 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1169_1_0j10 n1169_1_1j10
private theorem n1169_0_0j4 : SpanFeatureComponent (atomOwner ⟨1169,by decide⟩) 113 (⟨98171,172800,by decide,by decide⟩ : ℚ) (⟨1861861,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1169_valid endpointValue1170_valid endpointPass1169_4
theorem atomReplay1169 : Numerics.SpanFeatureBounds (atomOwner ⟨1169,by decide⟩) (atomSpan ⟨1169,by decide⟩) (atomLeft ⟨1169,by decide⟩) (atomRight ⟨1169,by decide⟩) := by
  have hs : atomSpan ⟨1169,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1169,by decide⟩ = (⟨98171,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1169,by decide⟩ = (⟨1861861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1169_0_0j0
  · exact n1169_0_0j1
  · exact n1169_0_0j2
  · exact n1169_0_0j3
  · exact n1169_0_0j4
  · exact n1169_0_0j5
  · exact n1169_0_0j6
  · exact n1169_0_0j7
  · exact n1169_0_0j8
  · exact n1169_0_0j9
  · exact n1169_0_0j10
private theorem n1170_0_0j0 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t0
private theorem n1170_0_0j1 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t1
private theorem n1170_0_0j2 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t2
private theorem n1170_0_0j3 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t3
private theorem n1170_0_0j5 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t5
private theorem n1170_0_0j6 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1170_0_0v (fun _ => activeSpan113) n1170_0_0t6
private theorem n1170_0_0j7 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t7
private theorem n1170_0_0j8 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t8
private theorem n1170_0_0j9 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_0_0v (by simp) n1170_0_0t9
private theorem n1170_3_0j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨25738793063,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_3_0v (by simp) n1170_3_0t10
private theorem n1170_3_1j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨25738793063,45298483200,by decide,by decide⟩ : ℚ) (⟨3217402403,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_3_1v (by simp) n1170_3_1t10
private theorem n1170_2_0j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨3217402403,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1170_3_0j10 n1170_3_1j10
private theorem n1170_2_1j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨3217402403,5662310400,by decide,by decide⟩ : ℚ) (⟨402188597,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_2_1v (by simp) n1170_2_1t10
private theorem n1170_1_0j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨402188597,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1170_2_0j10 n1170_2_1j10
private theorem n1170_2_2j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨402188597,707788800,by decide,by decide⟩ : ℚ) (⟨119170923,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_2_2v (by simp) n1170_2_2t10
private theorem n1170_3_6j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨119170923,209715200,by decide,by decide⟩ : ℚ) (⟨25741343249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_3_6v (by simp) n1170_3_6t10
private theorem n1170_3_7j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨25741343249,45298483200,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1170_3_7v (by simp) n1170_3_7t10
private theorem n1170_2_3j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨119170923,209715200,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1170_3_6j10 n1170_3_7j10
private theorem n1170_1_1j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨402188597,707788800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1170_2_2j10 n1170_2_3j10
private theorem n1170_0_0j10 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1170_1_0j10 n1170_1_1j10
private theorem n1170_0_0j4 : SpanFeatureComponent (atomOwner ⟨1170,by decide⟩) 113 (⟨1861861,3276800,by decide,by decide⟩ : ℚ) (⟨6284611,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1170_valid endpointValue1171_valid endpointPass1170_4
theorem atomReplay1170 : Numerics.SpanFeatureBounds (atomOwner ⟨1170,by decide⟩) (atomSpan ⟨1170,by decide⟩) (atomLeft ⟨1170,by decide⟩) (atomRight ⟨1170,by decide⟩) := by
  have hs : atomSpan ⟨1170,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1170,by decide⟩ = (⟨1861861,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1170,by decide⟩ = (⟨6284611,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1170_0_0j0
  · exact n1170_0_0j1
  · exact n1170_0_0j2
  · exact n1170_0_0j3
  · exact n1170_0_0j4
  · exact n1170_0_0j5
  · exact n1170_0_0j6
  · exact n1170_0_0j7
  · exact n1170_0_0j8
  · exact n1170_0_0j9
  · exact n1170_0_0j10
private theorem n1171_0_0j0 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t0
private theorem n1171_0_0j1 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t1
private theorem n1171_0_0j2 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t2
private theorem n1171_0_0j3 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t3
private theorem n1171_0_0j5 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t5
private theorem n1171_0_0j6 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1171_0_0v (fun _ => activeSpan113) n1171_0_0t6
private theorem n1171_0_0j7 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t7
private theorem n1171_0_0j8 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t8
private theorem n1171_0_0j9 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_0_0v (by simp) n1171_0_0t9
private theorem n1171_3_0j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨953414429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_3_0v (by simp) n1171_3_0t10
private theorem n1171_3_1j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨953414429,1677721600,by decide,by decide⟩ : ℚ) (⟨3217826503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_3_1v (by simp) n1171_3_1t10
private theorem n1171_2_0j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨3217826503,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1171_3_0j10 n1171_3_1j10
private theorem n1171_2_1j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨3217826503,5662310400,by decide,by decide⟩ : ℚ) (⟨14897833,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_2_1v (by simp) n1171_2_1t10
private theorem n1171_1_0j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨14897833,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1171_2_0j10 n1171_2_1j10
private theorem n1171_2_2j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨14897833,26214400,by decide,by decide⟩ : ℚ) (⟨3218037101,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_2_2v (by simp) n1171_2_2t10
private theorem n1171_3_6j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨3218037101,5662310400,by decide,by decide⟩ : ℚ) (⟨953508027,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_3_6v (by simp) n1171_3_6t10
private theorem n1171_3_7j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨953508027,1677721600,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1171_3_7v (by simp) n1171_3_7t10
private theorem n1171_2_3j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨3218037101,5662310400,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1171_3_6j10 n1171_3_7j10
private theorem n1171_1_1j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨14897833,26214400,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1171_2_2j10 n1171_2_3j10
private theorem n1171_0_0j10 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1171_1_0j10 n1171_1_1j10
private theorem n1171_0_0j4 : SpanFeatureComponent (atomOwner ⟨1171,by decide⟩) 113 (⟨6284611,11059200,by decide,by decide⟩ : ℚ) (⟨50283469,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1171_valid endpointValue1172_valid endpointPass1171_4
theorem atomReplay1171 : Numerics.SpanFeatureBounds (atomOwner ⟨1171,by decide⟩) (atomSpan ⟨1171,by decide⟩) (atomLeft ⟨1171,by decide⟩) (atomRight ⟨1171,by decide⟩) := by
  have hs : atomSpan ⟨1171,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1171,by decide⟩ = (⟨6284611,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1171,by decide⟩ = (⟨50283469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1171_0_0j0
  · exact n1171_0_0j1
  · exact n1171_0_0j2
  · exact n1171_0_0j3
  · exact n1171_0_0j4
  · exact n1171_0_0j5
  · exact n1171_0_0j6
  · exact n1171_0_0j7
  · exact n1171_0_0j8
  · exact n1171_0_0j9
  · exact n1171_0_0j10
private theorem n1172_0_0j0 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t0
private theorem n1172_0_0j1 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t1
private theorem n1172_0_0j2 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t2
private theorem n1172_0_0j3 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t3
private theorem n1172_0_0j5 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t5
private theorem n1172_0_0j6 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1172_0_0v (fun _ => activeSpan113) n1172_0_0t6
private theorem n1172_0_0j7 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t7
private theorem n1172_0_0j8 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t8
private theorem n1172_0_0j9 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_0_0v (by simp) n1172_0_0t9
private theorem n1172_3_0j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨25745554999,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_3_0v (by simp) n1172_3_0t10
private theorem n1172_3_1j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨25745554999,45298483200,by decide,by decide⟩ : ℚ) (⟨119194321,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_3_1v (by simp) n1172_3_1t10
private theorem n1172_2_0j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨119194321,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1172_3_0j10 n1172_3_1j10
private theorem n1172_2_1j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨119194321,209715200,by decide,by decide⟩ : ℚ) (⟨402293881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_2_1v (by simp) n1172_2_1t10
private theorem n1172_1_0j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨402293881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1172_2_0j10 n1172_2_1j10
private theorem n1172_2_2j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨402293881,707788800,by decide,by decide⟩ : ℚ) (⟨3218455153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_2_2v (by simp) n1172_2_2t10
private theorem n1172_3_6j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨3218455153,5662310400,by decide,by decide⟩ : ℚ) (⟨25748056801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_3_6v (by simp) n1172_3_6t10
private theorem n1172_3_7j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨25748056801,45298483200,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1172_3_7v (by simp) n1172_3_7t10
private theorem n1172_2_3j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨3218455153,5662310400,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1172_3_6j10 n1172_3_7j10
private theorem n1172_1_1j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨402293881,707788800,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1172_2_2j10 n1172_2_3j10
private theorem n1172_0_0j10 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1172_1_0j10 n1172_1_1j10
private theorem n1172_0_0j4 : SpanFeatureComponent (atomOwner ⟨1172,by decide⟩) 113 (⟨50283469,88473600,by decide,by decide⟩ : ℚ) (⟨29103,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1172_valid endpointValue1173_valid endpointPass1172_4
theorem atomReplay1172 : Numerics.SpanFeatureBounds (atomOwner ⟨1172,by decide⟩) (atomSpan ⟨1172,by decide⟩) (atomLeft ⟨1172,by decide⟩) (atomRight ⟨1172,by decide⟩) := by
  have hs : atomSpan ⟨1172,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1172,by decide⟩ = (⟨50283469,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1172,by decide⟩ = (⟨29103,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1172_0_0j0
  · exact n1172_0_0j1
  · exact n1172_0_0j2
  · exact n1172_0_0j3
  · exact n1172_0_0j4
  · exact n1172_0_0j5
  · exact n1172_0_0j6
  · exact n1172_0_0j7
  · exact n1172_0_0j8
  · exact n1172_0_0j9
  · exact n1172_0_0j10
private theorem n1173_0_0j0 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t0
private theorem n1173_0_0j1 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t1
private theorem n1173_0_0j2 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t2
private theorem n1173_0_0j3 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t3
private theorem n1173_0_0j5 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t5
private theorem n1173_0_0j6 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1173_0_0v (fun _ => activeSpan113) n1173_0_0t6
private theorem n1173_0_0j7 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t7
private theorem n1173_0_0j8 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t8
private theorem n1173_0_0j9 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_0_0v (by simp) n1173_0_0t9
private theorem n1173_2_0j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨25748886239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_2_0v (by simp) n1173_2_0t10
private theorem n1173_2_1j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨25748886239,45298483200,by decide,by decide⟩ : ℚ) (⟨3218662511,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_2_1v (by simp) n1173_2_1t10
private theorem n1173_1_0j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨3218662511,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1173_2_0j10 n1173_2_1j10
private theorem n1173_2_2j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨3218662511,5662310400,by decide,by decide⟩ : ℚ) (⟨953693087,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_2_2v (by simp) n1173_2_2t10
private theorem n1173_2_3j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨953693087,1677721600,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1173_2_3v (by simp) n1173_2_3t10
private theorem n1173_1_1j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨3218662511,5662310400,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1173_2_2j10 n1173_2_3j10
private theorem n1173_0_0j10 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1173_1_0j10 n1173_1_1j10
private theorem n1173_0_0j4 : SpanFeatureComponent (atomOwner ⟨1173,by decide⟩) 113 (⟨29103,51200,by decide,by decide⟩ : ℚ) (⟨402345719,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1173_valid endpointValue1174_valid endpointPass1173_4
theorem atomReplay1173 : Numerics.SpanFeatureBounds (atomOwner ⟨1173,by decide⟩) (atomSpan ⟨1173,by decide⟩) (atomLeft ⟨1173,by decide⟩) (atomRight ⟨1173,by decide⟩) := by
  have hs : atomSpan ⟨1173,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1173,by decide⟩ = (⟨29103,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1173,by decide⟩ = (⟨402345719,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1173_0_0j0
  · exact n1173_0_0j1
  · exact n1173_0_0j2
  · exact n1173_0_0j3
  · exact n1173_0_0j4
  · exact n1173_0_0j5
  · exact n1173_0_0j6
  · exact n1173_0_0j7
  · exact n1173_0_0j8
  · exact n1173_0_0j9
  · exact n1173_0_0j10
private theorem n1174_0_0j0 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t0
private theorem n1174_0_0j1 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t1
private theorem n1174_0_0j2 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t2
private theorem n1174_0_0j3 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t3
private theorem n1174_0_0j5 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t5
private theorem n1174_0_0j6 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1174_0_0v (fun _ => activeSpan113) n1174_0_0t6
private theorem n1174_0_0j7 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t7
private theorem n1174_0_0j8 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t8
private theorem n1174_0_0j9 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_0_0v (by simp) n1174_0_0t9
private theorem n1174_2_0j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨25750538083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_2_0v (by simp) n1174_2_0t10
private theorem n1174_2_1j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨25750538083,45298483200,by decide,by decide⟩ : ℚ) (⟨119217359,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_2_1v (by simp) n1174_2_1t10
private theorem n1174_1_0j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨119217359,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1174_2_0j10 n1174_2_1j10
private theorem n1174_2_2j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨119217359,209715200,by decide,by decide⟩ : ℚ) (⟨25751360393,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_2_2v (by simp) n1174_2_2t10
private theorem n1174_2_3j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨25751360393,45298483200,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1174_2_3v (by simp) n1174_2_3t10
private theorem n1174_1_1j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨119217359,209715200,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1174_2_2j10 n1174_2_3j10
private theorem n1174_0_0j10 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1174_1_0j10 n1174_1_1j10
private theorem n1174_0_0j4 : SpanFeatureComponent (atomOwner ⟨1174,by decide⟩) 113 (⟨402345719,707788800,by decide,by decide⟩ : ℚ) (⟨50296427,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1174_valid endpointValue1175_valid endpointPass1174_4
theorem atomReplay1174 : Numerics.SpanFeatureBounds (atomOwner ⟨1174,by decide⟩) (atomSpan ⟨1174,by decide⟩) (atomLeft ⟨1174,by decide⟩) (atomRight ⟨1174,by decide⟩) := by
  have hs : atomSpan ⟨1174,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1174,by decide⟩ = (⟨402345719,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1174,by decide⟩ = (⟨50296427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1174_0_0j0
  · exact n1174_0_0j1
  · exact n1174_0_0j2
  · exact n1174_0_0j3
  · exact n1174_0_0j4
  · exact n1174_0_0j5
  · exact n1174_0_0j6
  · exact n1174_0_0j7
  · exact n1174_0_0j8
  · exact n1174_0_0j9
  · exact n1174_0_0j10
private theorem n1175_0_0j0 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t0
private theorem n1175_0_0j1 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t1
private theorem n1175_0_0j2 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t2
private theorem n1175_0_0j3 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t3
private theorem n1175_0_0j5 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t5
private theorem n1175_0_0j6 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1175_0_0v (fun _ => activeSpan113) n1175_0_0t6
private theorem n1175_0_0j7 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t7
private theorem n1175_0_0j8 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t8
private theorem n1175_0_0j9 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_0_0v (by simp) n1175_0_0t9
private theorem n1175_2_0j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨953784453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_2_0v (by simp) n1175_2_0t10
private theorem n1175_2_1j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨953784453,1677721600,by decide,by decide⟩ : ℚ) (⟨3219073651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_2_1v (by simp) n1175_2_1t10
private theorem n1175_1_0j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨3219073651,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1175_2_0j10 n1175_2_1j10
private theorem n1175_2_2j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨3219073651,5662310400,by decide,by decide⟩ : ℚ) (⟨25752997549,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_2_2v (by simp) n1175_2_2t10
private theorem n1175_2_3j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨25752997549,45298483200,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1175_2_3v (by simp) n1175_2_3t10
private theorem n1175_1_1j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨3219073651,5662310400,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1175_2_2j10 n1175_2_3j10
private theorem n1175_0_0j10 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1175_1_0j10 n1175_1_1j10
private theorem n1175_0_0j4 : SpanFeatureComponent (atomOwner ⟨1175,by decide⟩) 113 (⟨50296427,88473600,by decide,by decide⟩ : ℚ) (⟨14903591,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1175_valid endpointValue1176_valid endpointPass1175_4
theorem atomReplay1175 : Numerics.SpanFeatureBounds (atomOwner ⟨1175,by decide⟩) (atomSpan ⟨1175,by decide⟩) (atomLeft ⟨1175,by decide⟩) (atomRight ⟨1175,by decide⟩) := by
  have hs : atomSpan ⟨1175,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1175,by decide⟩ = (⟨50296427,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1175,by decide⟩ = (⟨14903591,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1175_0_0j0
  · exact n1175_0_0j1
  · exact n1175_0_0j2
  · exact n1175_0_0j3
  · exact n1175_0_0j4
  · exact n1175_0_0j5
  · exact n1175_0_0j6
  · exact n1175_0_0j7
  · exact n1175_0_0j8
  · exact n1175_0_0j9
  · exact n1175_0_0j10
private theorem n1176_0_0j0 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t0
private theorem n1176_0_0j1 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t1
private theorem n1176_0_0j2 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t2
private theorem n1176_0_0j3 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t3
private theorem n1176_0_0j5 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t5
private theorem n1176_0_0j6 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1176_0_0v (fun _ => activeSpan113) n1176_0_0t6
private theorem n1176_0_0j7 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t7
private theorem n1176_0_0j8 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t8
private theorem n1176_0_0j9 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_0_0v (by simp) n1176_0_0t9
private theorem n1176_2_0j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨25753812299,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_2_0v (by simp) n1176_2_0t10
private theorem n1176_2_1j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨25753812299,45298483200,by decide,by decide⟩ : ℚ) (⟨3219277337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_2_1v (by simp) n1176_2_1t10
private theorem n1176_1_0j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨3219277337,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1176_2_0j10 n1176_2_1j10
private theorem n1176_2_2j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨3219277337,5662310400,by decide,by decide⟩ : ℚ) (⟨953874979,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_2_2v (by simp) n1176_2_2t10
private theorem n1176_2_3j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨953874979,1677721600,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1176_2_3v (by simp) n1176_2_3t10
private theorem n1176_1_1j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨3219277337,5662310400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1176_2_2j10 n1176_2_3j10
private theorem n1176_0_0j10 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1176_1_0j10 n1176_1_1j10
private theorem n1176_0_0j4 : SpanFeatureComponent (atomOwner ⟨1176,by decide⟩) 113 (⟨14903591,26214400,by decide,by decide⟩ : ℚ) (⟨6287849,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1176_valid endpointValue1177_valid endpointPass1176_4
theorem atomReplay1176 : Numerics.SpanFeatureBounds (atomOwner ⟨1176,by decide⟩) (atomSpan ⟨1176,by decide⟩) (atomLeft ⟨1176,by decide⟩) (atomRight ⟨1176,by decide⟩) := by
  have hs : atomSpan ⟨1176,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1176,by decide⟩ = (⟨14903591,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1176,by decide⟩ = (⟨6287849,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1176_0_0j0
  · exact n1176_0_0j1
  · exact n1176_0_0j2
  · exact n1176_0_0j3
  · exact n1176_0_0j4
  · exact n1176_0_0j5
  · exact n1176_0_0j6
  · exact n1176_0_0j7
  · exact n1176_0_0j8
  · exact n1176_0_0j9
  · exact n1176_0_0j10
private theorem n1177_0_0j0 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t0
private theorem n1177_0_0j1 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t1
private theorem n1177_0_0j2 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t2
private theorem n1177_0_0j3 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t3
private theorem n1177_0_0j5 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t5
private theorem n1177_0_0j6 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1177_0_0v (fun _ => activeSpan113) n1177_0_0t6
private theorem n1177_0_0j7 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t7
private theorem n1177_0_0j8 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t8
private theorem n1177_0_0j9 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_0_0v (by simp) n1177_0_0t9
private theorem n1177_2_0j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨25755433903,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_2_0v (by simp) n1177_2_0t10
private theorem n1177_2_1j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨25755433903,45298483200,by decide,by decide⟩ : ℚ) (⟨119239989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_2_1v (by simp) n1177_2_1t10
private theorem n1177_1_0j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨119239989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1177_2_0j10 n1177_2_1j10
private theorem n1177_2_2j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨119239989,209715200,by decide,by decide⟩ : ℚ) (⟨25756240661,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_2_2v (by simp) n1177_2_2t10
private theorem n1177_2_3j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨25756240661,45298483200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1177_2_3v (by simp) n1177_2_3t10
private theorem n1177_1_1j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨119239989,209715200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1177_2_2j10 n1177_2_3j10
private theorem n1177_0_0j10 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1177_1_0j10 n1177_1_1j10
private theorem n1177_0_0j4 : SpanFeatureComponent (atomOwner ⟨1177,by decide⟩) 113 (⟨6287849,11059200,by decide,by decide⟩ : ℚ) (⟨402447547,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1177_valid endpointValue1178_valid endpointPass1177_4
theorem atomReplay1177 : Numerics.SpanFeatureBounds (atomOwner ⟨1177,by decide⟩) (atomSpan ⟨1177,by decide⟩) (atomLeft ⟨1177,by decide⟩) (atomRight ⟨1177,by decide⟩) := by
  have hs : atomSpan ⟨1177,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1177,by decide⟩ = (⟨6287849,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1177,by decide⟩ = (⟨402447547,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1177_0_0j0
  · exact n1177_0_0j1
  · exact n1177_0_0j2
  · exact n1177_0_0j3
  · exact n1177_0_0j4
  · exact n1177_0_0j5
  · exact n1177_0_0j6
  · exact n1177_0_0j7
  · exact n1177_0_0j8
  · exact n1177_0_0j9
  · exact n1177_0_0j10
private theorem n1178_0_0j0 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t0
private theorem n1178_0_0j1 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t1
private theorem n1178_0_0j2 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t2
private theorem n1178_0_0j3 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t3
private theorem n1178_0_0j5 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t5
private theorem n1178_0_0j6 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1178_0_0v (fun _ => activeSpan113) n1178_0_0t6
private theorem n1178_0_0j7 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t7
private theorem n1178_0_0j8 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t8
private theorem n1178_0_0j9 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_0_0v (by simp) n1178_0_0t9
private theorem n1178_2_0j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨953964617,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_2_0v (by simp) n1178_2_0t10
private theorem n1178_2_1j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨953964617,1677721600,by decide,by decide⟩ : ℚ) (⟨3219680701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_2_1v (by simp) n1178_2_1t10
private theorem n1178_1_0j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨3219680701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1178_2_0j10 n1178_2_1j10
private theorem n1178_2_2j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨3219680701,5662310400,by decide,by decide⟩ : ℚ) (⟨25757845849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_2_2v (by simp) n1178_2_2t10
private theorem n1178_2_3j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨25757845849,45298483200,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1178_2_3v (by simp) n1178_2_3t10
private theorem n1178_1_1j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨3219680701,5662310400,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1178_2_2j10 n1178_2_3j10
private theorem n1178_0_0j10 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1178_1_0j10 n1178_1_1j10
private theorem n1178_0_0j4 : SpanFeatureComponent (atomOwner ⟨1178,by decide⟩) 113 (⟨402447547,707788800,by decide,by decide⟩ : ℚ) (⟨1863299,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1178_valid endpointValue1179_valid endpointPass1178_4
theorem atomReplay1178 : Numerics.SpanFeatureBounds (atomOwner ⟨1178,by decide⟩) (atomSpan ⟨1178,by decide⟩) (atomLeft ⟨1178,by decide⟩) (atomRight ⟨1178,by decide⟩) := by
  have hs : atomSpan ⟨1178,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1178,by decide⟩ = (⟨402447547,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1178,by decide⟩ = (⟨1863299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1178_0_0j0
  · exact n1178_0_0j1
  · exact n1178_0_0j2
  · exact n1178_0_0j3
  · exact n1178_0_0j4
  · exact n1178_0_0j5
  · exact n1178_0_0j6
  · exact n1178_0_0j7
  · exact n1178_0_0j8
  · exact n1178_0_0j9
  · exact n1178_0_0j10
private theorem n1179_0_0j0 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t0
private theorem n1179_0_0j1 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t1
private theorem n1179_0_0j2 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t2
private theorem n1179_0_0j3 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t3
private theorem n1179_0_0j5 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t5
private theorem n1179_0_0j6 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1179_0_0v (fun _ => activeSpan113) n1179_0_0t6
private theorem n1179_0_0j7 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t7
private theorem n1179_0_0j8 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t8
private theorem n1179_0_0j9 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_0_0v (by simp) n1179_0_0t9
private theorem n1179_2_0j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨25758644183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_2_0v (by simp) n1179_2_0t10
private theorem n1179_2_1j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨25758644183,45298483200,by decide,by decide⟩ : ℚ) (⟨3219880283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_2_1v (by simp) n1179_2_1t10
private theorem n1179_1_0j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨3219880283,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1179_2_0j10 n1179_2_1j10
private theorem n1179_2_2j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨3219880283,5662310400,by decide,by decide⟩ : ℚ) (⟨954053319,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_2_2v (by simp) n1179_2_2t10
private theorem n1179_2_3j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨954053319,1677721600,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1179_2_3v (by simp) n1179_2_3t10
private theorem n1179_1_1j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨3219880283,5662310400,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1179_2_2j10 n1179_2_3j10
private theorem n1179_0_0j10 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1179_1_0j10 n1179_1_1j10
private theorem n1179_0_0j4 : SpanFeatureComponent (atomOwner ⟨1179,by decide⟩) 113 (⟨1863299,3276800,by decide,by decide⟩ : ℚ) (⟨402497441,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1179_valid endpointValue1180_valid endpointPass1179_4
theorem atomReplay1179 : Numerics.SpanFeatureBounds (atomOwner ⟨1179,by decide⟩) (atomSpan ⟨1179,by decide⟩) (atomLeft ⟨1179,by decide⟩) (atomRight ⟨1179,by decide⟩) := by
  have hs : atomSpan ⟨1179,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1179,by decide⟩ = (⟨1863299,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1179,by decide⟩ = (⟨402497441,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1179_0_0j0
  · exact n1179_0_0j1
  · exact n1179_0_0j2
  · exact n1179_0_0j3
  · exact n1179_0_0j4
  · exact n1179_0_0j5
  · exact n1179_0_0j6
  · exact n1179_0_0j7
  · exact n1179_0_0j8
  · exact n1179_0_0j9
  · exact n1179_0_0j10
private theorem n1180_0_0j0 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t0
private theorem n1180_0_0j1 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t1
private theorem n1180_0_0j2 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t2
private theorem n1180_0_0j3 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t3
private theorem n1180_0_0j5 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t5
private theorem n1180_0_0j6 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1180_0_0v (fun _ => activeSpan113) n1180_0_0t6
private theorem n1180_0_0j7 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t7
private theorem n1180_0_0j8 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t8
private theorem n1180_0_0j9 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_0_0v (by simp) n1180_0_0t9
private theorem n1180_2_0j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨25760232091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_2_0v (by simp) n1180_2_0t10
private theorem n1180_2_1j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨25760232091,45298483200,by decide,by decide⟩ : ℚ) (⟨119262163,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_2_1v (by simp) n1180_2_1t10
private theorem n1180_1_0j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨119262163,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1180_2_0j10 n1180_2_1j10
private theorem n1180_2_2j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨119262163,209715200,by decide,by decide⟩ : ℚ) (⟨25761021569,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_2_2v (by simp) n1180_2_2t10
private theorem n1180_2_3j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨25761021569,45298483200,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1180_2_3v (by simp) n1180_2_3t10
private theorem n1180_1_1j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨119262163,209715200,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1180_2_2j10 n1180_2_3j10
private theorem n1180_0_0j10 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1180_1_0j10 n1180_1_1j10
private theorem n1180_0_0j4 : SpanFeatureComponent (atomOwner ⟨1180,by decide⟩) 113 (⟨402497441,707788800,by decide,by decide⟩ : ℚ) (⟨3071,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1180_valid endpointValue1181_valid endpointPass1180_4
theorem atomReplay1180 : Numerics.SpanFeatureBounds (atomOwner ⟨1180,by decide⟩) (atomSpan ⟨1180,by decide⟩) (atomLeft ⟨1180,by decide⟩) (atomRight ⟨1180,by decide⟩) := by
  have hs : atomSpan ⟨1180,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1180,by decide⟩ = (⟨402497441,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1180,by decide⟩ = (⟨3071,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1180_0_0j0
  · exact n1180_0_0j1
  · exact n1180_0_0j2
  · exact n1180_0_0j3
  · exact n1180_0_0j4
  · exact n1180_0_0j5
  · exact n1180_0_0j6
  · exact n1180_0_0j7
  · exact n1180_0_0j8
  · exact n1180_0_0j9
  · exact n1180_0_0j10
private theorem n1181_0_0j0 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t0
private theorem n1181_0_0j1 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t1
private theorem n1181_0_0j2 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t2
private theorem n1181_0_0j3 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t3
private theorem n1181_0_0j5 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t5
private theorem n1181_0_0j6 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1181_0_0v (fun _ => activeSpan113) n1181_0_0t6
private theorem n1181_0_0j7 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t7
private theorem n1181_0_0j8 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t8
private theorem n1181_0_0j9 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_0_0v (by simp) n1181_0_0t9
private theorem n1181_2_0j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨954141037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_2_0v (by simp) n1181_2_0t10
private theorem n1181_2_1j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨954141037,1677721600,by decide,by decide⟩ : ℚ) (⟨3220275007,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_2_1v (by simp) n1181_2_1t10
private theorem n1181_1_0j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨3220275007,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1181_2_0j10 n1181_2_1j10
private theorem n1181_2_2j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3220275007,5662310400,by decide,by decide⟩ : ℚ) (⟨25762591333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_2_2v (by simp) n1181_2_2t10
private theorem n1181_2_3j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨25762591333,45298483200,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1181_2_3v (by simp) n1181_2_3t10
private theorem n1181_1_1j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3220275007,5662310400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1181_2_2j10 n1181_2_3j10
private theorem n1181_0_0j10 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1181_1_0j10 n1181_1_1j10
private theorem n1181_0_0j4 : SpanFeatureComponent (atomOwner ⟨1181,by decide⟩) 113 (⟨3071,5400,by decide,by decide⟩ : ℚ) (⟨14909133,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1181_valid endpointValue1182_valid endpointPass1181_4
theorem atomReplay1181 : Numerics.SpanFeatureBounds (atomOwner ⟨1181,by decide⟩) (atomSpan ⟨1181,by decide⟩) (atomLeft ⟨1181,by decide⟩) (atomRight ⟨1181,by decide⟩) := by
  have hs : atomSpan ⟨1181,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1181,by decide⟩ = (⟨3071,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1181,by decide⟩ = (⟨14909133,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1181_0_0j0
  · exact n1181_0_0j1
  · exact n1181_0_0j2
  · exact n1181_0_0j3
  · exact n1181_0_0j4
  · exact n1181_0_0j5
  · exact n1181_0_0j6
  · exact n1181_0_0j7
  · exact n1181_0_0j8
  · exact n1181_0_0j9
  · exact n1181_0_0j10
private theorem n1182_0_0j0 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t0
private theorem n1182_0_0j1 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t1
private theorem n1182_0_0j2 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t2
private theorem n1182_0_0j3 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t3
private theorem n1182_0_0j5 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t5
private theorem n1182_0_0j6 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1182_0_0v (fun _ => activeSpan113) n1182_0_0t6
private theorem n1182_0_0j7 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t7
private theorem n1182_0_0j8 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t8
private theorem n1182_0_0j9 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_0_0v (by simp) n1182_0_0t9
private theorem n1182_2_0j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨25763371523,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_2_0v (by simp) n1182_2_0t10
private theorem n1182_2_1j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨25763371523,45298483200,by decide,by decide⟩ : ℚ) (⟨3220470053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_2_1v (by simp) n1182_2_1t10
private theorem n1182_1_0j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨3220470053,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1182_2_0j10 n1182_2_1j10
private theorem n1182_2_2j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨3220470053,5662310400,by decide,by decide⟩ : ℚ) (⟨954227723,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_2_2v (by simp) n1182_2_2t10
private theorem n1182_2_3j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨954227723,1677721600,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1182_2_3v (by simp) n1182_2_3t10
private theorem n1182_1_1j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨3220470053,5662310400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1182_2_2j10 n1182_2_3j10
private theorem n1182_0_0j10 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1182_1_0j10 n1182_1_1j10
private theorem n1182_0_0j4 : SpanFeatureComponent (atomOwner ⟨1182,by decide⟩) 113 (⟨14909133,26214400,by decide,by decide⟩ : ℚ) (⟨50321359,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1182_valid endpointValue1183_valid endpointPass1182_4
theorem atomReplay1182 : Numerics.SpanFeatureBounds (atomOwner ⟨1182,by decide⟩) (atomSpan ⟨1182,by decide⟩) (atomLeft ⟨1182,by decide⟩) (atomRight ⟨1182,by decide⟩) := by
  have hs : atomSpan ⟨1182,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1182,by decide⟩ = (⟨14909133,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1182,by decide⟩ = (⟨50321359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1182_0_0j0
  · exact n1182_0_0j1
  · exact n1182_0_0j2
  · exact n1182_0_0j3
  · exact n1182_0_0j4
  · exact n1182_0_0j5
  · exact n1182_0_0j6
  · exact n1182_0_0j7
  · exact n1182_0_0j8
  · exact n1182_0_0j9
  · exact n1182_0_0j10
private theorem n1183_0_0j0 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t0
private theorem n1183_0_0j1 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t1
private theorem n1183_0_0j2 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t2
private theorem n1183_0_0j3 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t3
private theorem n1183_0_0j5 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t5
private theorem n1183_0_0j6 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1183_0_0v (fun _ => activeSpan113) n1183_0_0t6
private theorem n1183_0_0j7 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t7
private theorem n1183_0_0j8 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t8
private theorem n1183_0_0j9 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_0_0v (by simp) n1183_0_0t9
private theorem n1183_2_0j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨25764922279,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_2_0v (by simp) n1183_2_0t10
private theorem n1183_2_1j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨25764922279,45298483200,by decide,by decide⟩ : ℚ) (⟨119283833,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_2_1v (by simp) n1183_2_1t10
private theorem n1183_1_0j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨119283833,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1183_2_0j10 n1183_2_1j10
private theorem n1183_2_2j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨119283833,209715200,by decide,by decide⟩ : ℚ) (⟨25765692749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_2_2v (by simp) n1183_2_2t10
private theorem n1183_2_3j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨25765692749,45298483200,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1183_2_3v (by simp) n1183_2_3t10
private theorem n1183_1_1j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨119283833,209715200,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1183_2_2j10 n1183_2_3j10
private theorem n1183_0_0j10 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1183_1_0j10 n1183_1_1j10
private theorem n1183_0_0j4 : SpanFeatureComponent (atomOwner ⟨1183,by decide⟩) 113 (⟨50321359,88473600,by decide,by decide⟩ : ℚ) (⟨402594949,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1183_valid endpointValue1184_valid endpointPass1183_4
theorem atomReplay1183 : Numerics.SpanFeatureBounds (atomOwner ⟨1183,by decide⟩) (atomSpan ⟨1183,by decide⟩) (atomLeft ⟨1183,by decide⟩) (atomRight ⟨1183,by decide⟩) := by
  have hs : atomSpan ⟨1183,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1183,by decide⟩ = (⟨50321359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1183,by decide⟩ = (⟨402594949,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1183_0_0j0
  · exact n1183_0_0j1
  · exact n1183_0_0j2
  · exact n1183_0_0j3
  · exact n1183_0_0j4
  · exact n1183_0_0j5
  · exact n1183_0_0j6
  · exact n1183_0_0j7
  · exact n1183_0_0j8
  · exact n1183_0_0j9
  · exact n1183_0_0j10

theorem replayPart36 : CoversIndices AtomReplayed 1152 1184 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1152 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1152
  · intro h
    exact atomReplay1153
  · intro h
    exact atomReplay1154
  · intro h
    exact atomReplay1155
  · intro h
    exact atomReplay1156
  · intro h
    exact atomReplay1157
  · intro h
    exact atomReplay1158
  · intro h
    exact atomReplay1159
  · intro h
    exact atomReplay1160
  · intro h
    exact atomReplay1161
  · intro h
    exact atomReplay1162
  · intro h
    exact atomReplay1163
  · intro h
    exact atomReplay1164
  · intro h
    exact atomReplay1165
  · intro h
    exact atomReplay1166
  · intro h
    exact atomReplay1167
  · intro h
    exact atomReplay1168
  · intro h
    exact atomReplay1169
  · intro h
    exact atomReplay1170
  · intro h
    exact atomReplay1171
  · intro h
    exact atomReplay1172
  · intro h
    exact atomReplay1173
  · intro h
    exact atomReplay1174
  · intro h
    exact atomReplay1175
  · intro h
    exact atomReplay1176
  · intro h
    exact atomReplay1177
  · intro h
    exact atomReplay1178
  · intro h
    exact atomReplay1179
  · intro h
    exact atomReplay1180
  · intro h
    exact atomReplay1181
  · intro h
    exact atomReplay1182
  · intro h
    exact atomReplay1183
end Frankl.CertificateFeature
