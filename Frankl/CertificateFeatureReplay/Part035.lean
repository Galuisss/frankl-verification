import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part035
import Frankl.CertificateFeatureReplay.Part033
import Frankl.CertificateActiveSets.Part027
import Frankl.CertificateActiveSets.Part028
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part014
import Frankl.CertificateDerivativeRegions.Part015
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1120_0_0j0 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t0
private theorem n1120_0_0j1 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t1
private theorem n1120_0_0j2 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t2
private theorem n1120_0_0j3 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t3
private theorem n1120_0_0j6 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1120_0_0v (fun _ => activeSpan111) n1120_0_0t6
private theorem n1120_0_0j7 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t7
private theorem n1120_0_0j8 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t8
private theorem n1120_0_0j9 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_0_0v (by simp) n1120_0_0t9
private theorem n1120_1_0j5 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨772723,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_1_0v (by simp) n1120_1_0t5
private theorem n1120_6_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨937363821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_6_0v (by simp) n1120_6_0t10
private theorem n1120_6_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨937363821,1677721600,by decide,by decide⟩ : ℚ) (⟨3163651903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_6_1v (by simp) n1120_6_1t10
private theorem n1120_5_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3163651903,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_6_0j10 n1120_6_1j10
private theorem n1120_5_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3163651903,5662310400,by decide,by decide⟩ : ℚ) (⟨14646989,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_5_1v (by simp) n1120_5_1t10
private theorem n1120_4_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨14646989,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_5_0j10 n1120_5_1j10
private theorem n1120_4_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨14646989,26214400,by decide,by decide⟩ : ℚ) (⟨49436623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_4_1v (by simp) n1120_4_1t10
private theorem n1120_3_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨49436623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_4_0j10 n1120_4_1j10
private theorem n1120_3_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨49436623,88473600,by decide,by decide⟩ : ℚ) (⟨228901,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_3_1v (by simp) n1120_3_1t10
private theorem n1120_2_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨228901,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_3_0j10 n1120_3_1j10
private theorem n1120_2_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨228901,409600,by decide,by decide⟩ : ℚ) (⟨772723,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_2_1v (by simp) n1120_2_1t10
private theorem n1120_1_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨772723,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_2_0j10 n1120_2_1j10
private theorem n1120_1_1j5 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨772723,1382400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_1_1v (by simp) n1120_1_1t5
private theorem n1120_2_2j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨772723,1382400,by decide,by decide⟩ : ℚ) (⟨6183181,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_2_2v (by simp) n1120_2_2t10
private theorem n1120_3_6j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨6183181,11059200,by decide,by decide⟩ : ℚ) (⟨49470841,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_3_6v (by simp) n1120_3_6t10
private theorem n1120_4_14j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨49470841,88473600,by decide,by decide⟩ : ℚ) (⟨395787889,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_4_14v (by simp) n1120_4_14t10
private theorem n1120_5_30j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨395787889,707788800,by decide,by decide⟩ : ℚ) (⟨3166386913,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_5_30v (by simp) n1120_5_30t10
private theorem n1120_6_62j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3166386913,5662310400,by decide,by decide⟩ : ℚ) (⟨25331428801,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_6_62v (by simp) n1120_6_62t10
private theorem n1120_6_63j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨25331428801,45298483200,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1120_6_63v (by simp) n1120_6_63t10
private theorem n1120_5_31j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3166386913,5662310400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_6_62j10 n1120_6_63j10
private theorem n1120_4_15j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨395787889,707788800,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_5_30j10 n1120_5_31j10
private theorem n1120_3_7j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨49470841,88473600,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_4_14j10 n1120_4_15j10
private theorem n1120_2_3j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨6183181,11059200,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_3_6j10 n1120_3_7j10
private theorem n1120_1_1j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨772723,1382400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_2_2j10 n1120_2_3j10
private theorem n1120_0_0j5 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1120_1_0j5 n1120_1_1j5
private theorem n1120_0_0j10 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1120_1_0j10 n1120_1_1j10
private theorem n1120_0_0j4 : SpanFeatureComponent (atomOwner ⟨1120,by decide⟩) 111 (⟨3017,5400,by decide,by decide⟩ : ℚ) (⟨3579,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1120_valid endpointValue1121_valid endpointPass1120_4
theorem atomReplay1120 : Numerics.SpanFeatureBounds (atomOwner ⟨1120,by decide⟩) (atomSpan ⟨1120,by decide⟩) (atomLeft ⟨1120,by decide⟩) (atomRight ⟨1120,by decide⟩) := by
  have hs : atomSpan ⟨1120,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1120,by decide⟩ = (⟨3017,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1120,by decide⟩ = (⟨3579,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1120_0_0j0
  · exact n1120_0_0j1
  · exact n1120_0_0j2
  · exact n1120_0_0j3
  · exact n1120_0_0j4
  · exact n1120_0_0j5
  · exact n1120_0_0j6
  · exact n1120_0_0j7
  · exact n1120_0_0j8
  · exact n1120_0_0j9
  · exact n1120_0_0j10
private theorem n1121_0_0j0 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t0
private theorem n1121_0_0j1 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t1
private theorem n1121_0_0j2 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t2
private theorem n1121_0_0j3 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t3
private theorem n1121_0_0j6 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1121_0_0v (fun _ => activeSpan111) n1121_0_0t6
private theorem n1121_0_0j7 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t7
private theorem n1121_0_0j8 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t8
private theorem n1121_0_0j9 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_0_0v (by simp) n1121_0_0t9
private theorem n1121_1_0j5 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨773369,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_1_0v (by simp) n1121_1_0t5
private theorem n1121_6_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨25332092351,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_6_0v (by simp) n1121_6_0t10
private theorem n1121_6_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨25332092351,45298483200,by decide,by decide⟩ : ℚ) (⟨3166552799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_6_1v (by simp) n1121_6_1t10
private theorem n1121_5_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨3166552799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_6_0j10 n1121_6_1j10
private theorem n1121_5_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3166552799,5662310400,by decide,by decide⟩ : ℚ) (⟨395829359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_5_1v (by simp) n1121_5_1t10
private theorem n1121_4_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨395829359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_5_0j10 n1121_5_1j10
private theorem n1121_4_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨395829359,707788800,by decide,by decide⟩ : ℚ) (⟨49481207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_4_1v (by simp) n1121_4_1t10
private theorem n1121_3_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨49481207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_4_0j10 n1121_4_1j10
private theorem n1121_3_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨49481207,88473600,by decide,by decide⟩ : ℚ) (⟨6185771,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_3_1v (by simp) n1121_3_1t10
private theorem n1121_2_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨6185771,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_3_0j10 n1121_3_1j10
private theorem n1121_2_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨6185771,11059200,by decide,by decide⟩ : ℚ) (⟨773369,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_2_1v (by simp) n1121_2_1t10
private theorem n1121_1_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨773369,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_2_0j10 n1121_2_1j10
private theorem n1121_1_1j5 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨773369,1382400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_1_1v (by simp) n1121_1_1t5
private theorem n1121_2_2j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨773369,1382400,by decide,by decide⟩ : ℚ) (⟨229187,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_2_2v (by simp) n1121_2_2t10
private theorem n1121_3_6j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨229187,409600,by decide,by decide⟩ : ℚ) (⟨49508513,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_3_6v (by simp) n1121_3_6t10
private theorem n1121_4_14j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨49508513,88473600,by decide,by decide⟩ : ℚ) (⟨14669779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_4_14v (by simp) n1121_4_14t10
private theorem n1121_5_30j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨14669779,26214400,by decide,by decide⟩ : ℚ) (⟨3168734849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_5_30v (by simp) n1121_5_30t10
private theorem n1121_6_62j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3168734849,5662310400,by decide,by decide⟩ : ℚ) (⟨938893587,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_6_62v (by simp) n1121_6_62t10
private theorem n1121_6_63j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨938893587,1677721600,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1121_6_63v (by simp) n1121_6_63t10
private theorem n1121_5_31j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3168734849,5662310400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_6_62j10 n1121_6_63j10
private theorem n1121_4_15j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨14669779,26214400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_5_30j10 n1121_5_31j10
private theorem n1121_3_7j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨49508513,88473600,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_4_14j10 n1121_4_15j10
private theorem n1121_2_3j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨229187,409600,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_3_6j10 n1121_3_7j10
private theorem n1121_1_1j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨773369,1382400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_2_2j10 n1121_2_3j10
private theorem n1121_0_0j5 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1121_1_0j5 n1121_1_1j5
private theorem n1121_0_0j10 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1121_1_0j10 n1121_1_1j10
private theorem n1121_0_0j4 : SpanFeatureComponent (atomOwner ⟨1121,by decide⟩) 111 (⟨3579,6400,by decide,by decide⟩ : ℚ) (⟨1511,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1121_valid endpointValue1122_valid endpointPass1121_4
theorem atomReplay1121 : Numerics.SpanFeatureBounds (atomOwner ⟨1121,by decide⟩) (atomSpan ⟨1121,by decide⟩) (atomLeft ⟨1121,by decide⟩) (atomRight ⟨1121,by decide⟩) := by
  have hs : atomSpan ⟨1121,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1121,by decide⟩ = (⟨3579,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1121,by decide⟩ = (⟨1511,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1121_0_0j0
  · exact n1121_0_0j1
  · exact n1121_0_0j2
  · exact n1121_0_0j3
  · exact n1121_0_0j4
  · exact n1121_0_0j5
  · exact n1121_0_0j6
  · exact n1121_0_0j7
  · exact n1121_0_0j8
  · exact n1121_0_0j9
  · exact n1121_0_0j10
private theorem n1122_0_0j0 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t0
private theorem n1122_0_0j1 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t1
private theorem n1122_0_0j2 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t2
private theorem n1122_0_0j3 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t3
private theorem n1122_0_0j6 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1122_0_0v (fun _ => activeSpan111) n1122_0_0t6
private theorem n1122_0_0j7 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t7
private theorem n1122_0_0j8 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t8
private theorem n1122_0_0j9 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_0_0v (by simp) n1122_0_0t9
private theorem n1122_3_0j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨6189967,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_3_0v (by simp) n1122_3_0t5
private theorem n1122_7_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨25350618367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_7_0v (by simp) n1122_7_0t10
private theorem n1122_7_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨25350618367,45298483200,by decide,by decide⟩ : ℚ) (⟨117365101,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_7_1v (by simp) n1122_7_1t10
private theorem n1122_6_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨117365101,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_7_0j10 n1122_7_1j10
private theorem n1122_6_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨117365101,209715200,by decide,by decide⟩ : ℚ) (⟨396114751,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_6_1v (by simp) n1122_6_1t10
private theorem n1122_5_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨396114751,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_6_0j10 n1122_6_1j10
private theorem n1122_5_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨396114751,707788800,by decide,by decide⟩ : ℚ) (⟨1833933,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_5_1v (by simp) n1122_5_1t10
private theorem n1122_4_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨1833933,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_5_0j10 n1122_5_1j10
private theorem n1122_4_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1833933,3276800,by decide,by decide⟩ : ℚ) (⟨6189967,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_4_1v (by simp) n1122_4_1t10
private theorem n1122_3_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨6189967,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_4_0j10 n1122_4_1j10
private theorem n1122_3_1j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨6189967,11059200,by decide,by decide⟩ : ℚ) (⟨28661,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_3_1v (by simp) n1122_3_1t5
private theorem n1122_3_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨6189967,11059200,by decide,by decide⟩ : ℚ) (⟨28661,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_3_1v (by simp) n1122_3_1t10
private theorem n1122_2_0j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨28661,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1122_3_0j5 n1122_3_1j5
private theorem n1122_2_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨28661,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_3_0j10 n1122_3_1j10
private theorem n1122_2_1j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨28661,51200,by decide,by decide⟩ : ℚ) (⟨96751,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_2_1v (by simp) n1122_2_1t5
private theorem n1122_2_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨28661,51200,by decide,by decide⟩ : ℚ) (⟨96751,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_2_1v (by simp) n1122_2_1t10
private theorem n1122_1_0j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨96751,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1122_2_0j5 n1122_2_1j5
private theorem n1122_1_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨96751,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_2_0j10 n1122_2_1j10
private theorem n1122_1_1j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨96751,172800,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_1_1v (by simp) n1122_1_1t5
private theorem n1122_2_2j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨96751,172800,by decide,by decide⟩ : ℚ) (⟨774109,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_2_2v (by simp) n1122_2_2t10
private theorem n1122_3_6j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨774109,1382400,by decide,by decide⟩ : ℚ) (⟨6193081,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_3_6v (by simp) n1122_3_6t10
private theorem n1122_4_14j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨6193081,11059200,by decide,by decide⟩ : ℚ) (⟨49545073,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_4_14v (by simp) n1122_4_14t10
private theorem n1122_4_15j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨49545073,88473600,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1122_4_15v (by simp) n1122_4_15t10
private theorem n1122_3_7j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨6193081,11059200,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_4_14j10 n1122_4_15j10
private theorem n1122_2_3j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨774109,1382400,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_3_6j10 n1122_3_7j10
private theorem n1122_1_1j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨96751,172800,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_2_2j10 n1122_2_3j10
private theorem n1122_0_0j5 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1122_1_0j5 n1122_1_1j5
private theorem n1122_0_0j10 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1122_1_0j10 n1122_1_1j10
private theorem n1122_0_0j4 : SpanFeatureComponent (atomOwner ⟨1122,by decide⟩) 111 (⟨1511,2700,by decide,by decide⟩ : ℚ) (⟨14,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1122_valid endpointValue1123_valid endpointPass1122_4
theorem atomReplay1122 : Numerics.SpanFeatureBounds (atomOwner ⟨1122,by decide⟩) (atomSpan ⟨1122,by decide⟩) (atomLeft ⟨1122,by decide⟩) (atomRight ⟨1122,by decide⟩) := by
  have hs : atomSpan ⟨1122,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1122,by decide⟩ = (⟨1511,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1122,by decide⟩ = (⟨14,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1122_0_0j0
  · exact n1122_0_0j1
  · exact n1122_0_0j2
  · exact n1122_0_0j3
  · exact n1122_0_0j4
  · exact n1122_0_0j5
  · exact n1122_0_0j6
  · exact n1122_0_0j7
  · exact n1122_0_0j8
  · exact n1122_0_0j9
  · exact n1122_0_0j10
private theorem n1123_0_0j0 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t0
private theorem n1123_0_0j1 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t1
private theorem n1123_0_0j2 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t2
private theorem n1123_0_0j3 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t3
private theorem n1123_0_0j6 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1123_0_0v (fun _ => activeSpan112) n1123_0_0t6
private theorem n1123_0_0j7 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t7
private theorem n1123_0_0j8 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t8
private theorem n1123_0_0j9 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_0_0v (by simp) n1123_0_0t9
private theorem n1123_1_0j5 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨19357,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_1_0v (by simp) n1123_1_0t5
private theorem n1123_5_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨79272403,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_5_0v (by simp) n1123_5_0t10
private theorem n1123_5_1j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨79272403,141557760,by decide,by decide⟩ : ℚ) (⟨49545359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_5_1v (by simp) n1123_5_1t10
private theorem n1123_4_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨49545359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_5_0j10 n1123_5_1j10
private theorem n1123_4_1j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨49545359,88473600,by decide,by decide⟩ : ℚ) (⟨6193223,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_4_1v (by simp) n1123_4_1t10
private theorem n1123_3_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨6193223,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_4_0j10 n1123_4_1j10
private theorem n1123_3_1j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨6193223,11059200,by decide,by decide⟩ : ℚ) (⟨774179,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_3_1v (by simp) n1123_3_1t10
private theorem n1123_2_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨774179,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_3_0j10 n1123_3_1j10
private theorem n1123_2_1j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨774179,1382400,by decide,by decide⟩ : ℚ) (⟨19357,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_2_1v (by simp) n1123_2_1t10
private theorem n1123_1_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨19357,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_2_0j10 n1123_2_1j10
private theorem n1123_1_1j5 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨19357,34560,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_1_1v (by simp) n1123_1_1t5
private theorem n1123_2_2j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨19357,34560,by decide,by decide⟩ : ℚ) (⟨28683,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_2_2v (by simp) n1123_2_2t10
private theorem n1123_3_6j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨28683,51200,by decide,by decide⟩ : ℚ) (⟨6196337,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_3_6v (by simp) n1123_3_6t10
private theorem n1123_4_14j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨6196337,11059200,by decide,by decide⟩ : ℚ) (⟨1836083,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_4_14v (by simp) n1123_4_14t10
private theorem n1123_5_30j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨1836083,3276800,by decide,by decide⟩ : ℚ) (⟨79321741,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_5_30v (by simp) n1123_5_30t10
private theorem n1123_6_62j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨79321741,141557760,by decide,by decide⟩ : ℚ) (⟨117515923,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_6_62v (by simp) n1123_6_62t10
private theorem n1123_7_126j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨117515923,209715200,by decide,by decide⟩ : ℚ) (⟨25383682817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_7_126v (by simp) n1123_7_126t10
private theorem n1123_7_127j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨25383682817,45298483200,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1123_7_127v (by simp) n1123_7_127t10
private theorem n1123_6_63j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨117515923,209715200,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_7_126j10 n1123_7_127j10
private theorem n1123_5_31j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨79321741,141557760,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_6_62j10 n1123_6_63j10
private theorem n1123_4_15j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨1836083,3276800,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_5_30j10 n1123_5_31j10
private theorem n1123_3_7j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨6196337,11059200,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_4_14j10 n1123_4_15j10
private theorem n1123_2_3j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨28683,51200,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_3_6j10 n1123_3_7j10
private theorem n1123_1_1j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨19357,34560,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_2_2j10 n1123_2_3j10
private theorem n1123_0_0j5 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1123_1_0j5 n1123_1_1j5
private theorem n1123_0_0j10 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1123_1_0j10 n1123_1_1j10
private theorem n1123_0_0j4 : SpanFeatureComponent (atomOwner ⟨1123,by decide⟩) 112 (⟨14,25,by decide,by decide⟩ : ℚ) (⟨1513,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1123_valid endpointValue1124_valid endpointPass1123_4
theorem atomReplay1123 : Numerics.SpanFeatureBounds (atomOwner ⟨1123,by decide⟩) (atomSpan ⟨1123,by decide⟩) (atomLeft ⟨1123,by decide⟩) (atomRight ⟨1123,by decide⟩) := by
  have hs : atomSpan ⟨1123,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1123,by decide⟩ = (⟨14,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1123,by decide⟩ = (⟨1513,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1123_0_0j0
  · exact n1123_0_0j1
  · exact n1123_0_0j2
  · exact n1123_0_0j3
  · exact n1123_0_0j4
  · exact n1123_0_0j5
  · exact n1123_0_0j6
  · exact n1123_0_0j7
  · exact n1123_0_0j8
  · exact n1123_0_0j9
  · exact n1123_0_0j10
private theorem n1124_0_0j0 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t0
private theorem n1124_0_0j1 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t1
private theorem n1124_0_0j2 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t2
private theorem n1124_0_0j3 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t3
private theorem n1124_0_0j5 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t5
private theorem n1124_0_0j6 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1124_0_0v (fun _ => activeSpan112) n1124_0_0t6
private theorem n1124_0_0j7 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t7
private theorem n1124_0_0j8 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t8
private theorem n1124_0_0j9 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_0_0v (by simp) n1124_0_0t9
private theorem n1124_6_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨188030921,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_6_0v (by simp) n1124_6_0t10
private theorem n1124_6_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨188030921,335544320,by decide,by decide⟩ : ℚ) (⟨3173052799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_6_1v (by simp) n1124_6_1t10
private theorem n1124_5_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3173052799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_6_0j10 n1124_6_1j10
private theorem n1124_5_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨3173052799,5662310400,by decide,by decide⟩ : ℚ) (⟨14690349,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_5_1v (by simp) n1124_5_1t10
private theorem n1124_4_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨14690349,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_5_0j10 n1124_5_1j10
private theorem n1124_4_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨14690349,26214400,by decide,by decide⟩ : ℚ) (⟨49581919,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_4_1v (by simp) n1124_4_1t10
private theorem n1124_3_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨49581919,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_4_0j10 n1124_4_1j10
private theorem n1124_3_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨49581919,88473600,by decide,by decide⟩ : ℚ) (⟨45913,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_3_1v (by simp) n1124_3_1t10
private theorem n1124_2_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨45913,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_3_0j10 n1124_3_1j10
private theorem n1124_2_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨45913,81920,by decide,by decide⟩ : ℚ) (⟨774919,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_2_1v (by simp) n1124_2_1t10
private theorem n1124_1_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨774919,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_2_0j10 n1124_2_1j10
private theorem n1124_2_2j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨774919,1382400,by decide,by decide⟩ : ℚ) (⟨6200533,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_2_2v (by simp) n1124_2_2t10
private theorem n1124_3_6j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨6200533,11059200,by decide,by decide⟩ : ℚ) (⟨1984369,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_3_6v (by simp) n1124_3_6t10
private theorem n1124_4_14j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1984369,3538944,by decide,by decide⟩ : ℚ) (⟨396894097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_4_14v (by simp) n1124_4_14t10
private theorem n1124_5_30j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨396894097,707788800,by decide,by decide⟩ : ℚ) (⟨3175234849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_5_30v (by simp) n1124_5_30t10
private theorem n1124_6_62j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨3175234849,5662310400,by decide,by decide⟩ : ℚ) (⟨25402208833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_6_62v (by simp) n1124_6_62t10
private theorem n1124_6_63j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨25402208833,45298483200,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1124_6_63v (by simp) n1124_6_63t10
private theorem n1124_5_31j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨3175234849,5662310400,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_6_62j10 n1124_6_63j10
private theorem n1124_4_15j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨396894097,707788800,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_5_30j10 n1124_5_31j10
private theorem n1124_3_7j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1984369,3538944,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_4_14j10 n1124_4_15j10
private theorem n1124_2_3j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨6200533,11059200,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_3_6j10 n1124_3_7j10
private theorem n1124_1_1j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨774919,1382400,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_2_2j10 n1124_2_3j10
private theorem n1124_0_0j10 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1124_1_0j10 n1124_1_1j10
private theorem n1124_0_0j4 : SpanFeatureComponent (atomOwner ⟨1124,by decide⟩) 112 (⟨1513,2700,by decide,by decide⟩ : ℚ) (⟨3589,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1124_valid endpointValue1125_valid endpointPass1124_4
theorem atomReplay1124 : Numerics.SpanFeatureBounds (atomOwner ⟨1124,by decide⟩) (atomSpan ⟨1124,by decide⟩) (atomLeft ⟨1124,by decide⟩) (atomRight ⟨1124,by decide⟩) := by
  have hs : atomSpan ⟨1124,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1124,by decide⟩ = (⟨1513,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1124,by decide⟩ = (⟨3589,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1124_0_0j0
  · exact n1124_0_0j1
  · exact n1124_0_0j2
  · exact n1124_0_0j3
  · exact n1124_0_0j4
  · exact n1124_0_0j5
  · exact n1124_0_0j6
  · exact n1124_0_0j7
  · exact n1124_0_0j8
  · exact n1124_0_0j9
  · exact n1124_0_0j10
private theorem n1125_0_0j0 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t0
private theorem n1125_0_0j1 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t1
private theorem n1125_0_0j2 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t2
private theorem n1125_0_0j3 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t3
private theorem n1125_0_0j6 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1125_0_0v (fun _ => activeSpan112) n1125_0_0t6
private theorem n1125_0_0j7 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t7
private theorem n1125_0_0j8 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t8
private theorem n1125_0_0j9 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_0_0v (by simp) n1125_0_0t9
private theorem n1125_1_0j5 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨155113,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_1_0v (by simp) n1125_1_0t5
private theorem n1125_6_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨25402872383,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_6_0v (by simp) n1125_6_0t10
private theorem n1125_6_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨25402872383,45298483200,by decide,by decide⟩ : ℚ) (⟨635080147,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_6_1v (by simp) n1125_6_1t10
private theorem n1125_5_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨635080147,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_6_0j10 n1125_6_1j10
private theorem n1125_5_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨635080147,1132462080,by decide,by decide⟩ : ℚ) (⟨396935567,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_5_1v (by simp) n1125_5_1t10
private theorem n1125_4_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨396935567,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_5_0j10 n1125_5_1j10
private theorem n1125_4_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨396935567,707788800,by decide,by decide⟩ : ℚ) (⟨49619591,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_4_1v (by simp) n1125_4_1t10
private theorem n1125_3_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨49619591,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_4_0j10 n1125_4_1j10
private theorem n1125_3_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨49619591,88473600,by decide,by decide⟩ : ℚ) (⟨6203123,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_3_1v (by simp) n1125_3_1t10
private theorem n1125_2_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨6203123,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_3_0j10 n1125_3_1j10
private theorem n1125_2_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨6203123,11059200,by decide,by decide⟩ : ℚ) (⟨155113,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_2_1v (by simp) n1125_2_1t10
private theorem n1125_1_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨155113,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_2_0j10 n1125_2_1j10
private theorem n1125_1_1j5 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨155113,276480,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_1_1v (by simp) n1125_1_1t5
private theorem n1125_2_2j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨155113,276480,by decide,by decide⟩ : ℚ) (⟨229851,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_2_2v (by simp) n1125_2_2t10
private theorem n1125_3_6j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨229851,409600,by decide,by decide⟩ : ℚ) (⟨49653809,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_3_6v (by simp) n1125_3_6t10
private theorem n1125_4_14j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨49653809,88473600,by decide,by decide⟩ : ℚ) (⟨14713139,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_4_14v (by simp) n1125_4_14t10
private theorem n1125_5_30j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨14713139,26214400,by decide,by decide⟩ : ℚ) (⟨635627149,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_5_30v (by simp) n1125_5_30t10
private theorem n1125_6_62j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨635627149,1132462080,by decide,by decide⟩ : ℚ) (⟨941684371,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_6_62v (by simp) n1125_6_62t10
private theorem n1125_6_63j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨941684371,1677721600,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1125_6_63v (by simp) n1125_6_63t10
private theorem n1125_5_31j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨635627149,1132462080,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_6_62j10 n1125_6_63j10
private theorem n1125_4_15j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨14713139,26214400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_5_30j10 n1125_5_31j10
private theorem n1125_3_7j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨49653809,88473600,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_4_14j10 n1125_4_15j10
private theorem n1125_2_3j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨229851,409600,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_3_6j10 n1125_3_7j10
private theorem n1125_1_1j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨155113,276480,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_2_2j10 n1125_2_3j10
private theorem n1125_0_0j5 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1125_1_0j5 n1125_1_1j5
private theorem n1125_0_0j10 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1125_1_0j10 n1125_1_1j10
private theorem n1125_0_0j4 : SpanFeatureComponent (atomOwner ⟨1125,by decide⟩) 112 (⟨3589,6400,by decide,by decide⟩ : ℚ) (⟨3031,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1125_valid endpointValue1126_valid endpointPass1125_4
theorem atomReplay1125 : Numerics.SpanFeatureBounds (atomOwner ⟨1125,by decide⟩) (atomSpan ⟨1125,by decide⟩) (atomLeft ⟨1125,by decide⟩) (atomRight ⟨1125,by decide⟩) := by
  have hs : atomSpan ⟨1125,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1125,by decide⟩ = (⟨3589,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1125,by decide⟩ = (⟨3031,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1125_0_0j0
  · exact n1125_0_0j1
  · exact n1125_0_0j2
  · exact n1125_0_0j3
  · exact n1125_0_0j4
  · exact n1125_0_0j5
  · exact n1125_0_0j6
  · exact n1125_0_0j7
  · exact n1125_0_0j8
  · exact n1125_0_0j9
  · exact n1125_0_0j10
private theorem n1126_0_0j0 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t0
private theorem n1126_0_0j1 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t1
private theorem n1126_0_0j2 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t2
private theorem n1126_0_0j3 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t3
private theorem n1126_0_0j5 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t5
private theorem n1126_0_0j6 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1126_0_0v (fun _ => activeSpan112) n1126_0_0t6
private theorem n1126_0_0j7 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t7
private theorem n1126_0_0j8 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t8
private theorem n1126_0_0j9 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_0_0v (by simp) n1126_0_0t9
private theorem n1126_5_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨25426264447,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_5_0v (by simp) n1126_5_0t10
private theorem n1126_5_1j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨25426264447,45298483200,by decide,by decide⟩ : ℚ) (⟨117716013,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_5_1v (by simp) n1126_5_1t10
private theorem n1126_4_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨117716013,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_5_0j10 n1126_5_1j10
private theorem n1126_4_1j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨117716013,209715200,by decide,by decide⟩ : ℚ) (⟨397303903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_4_1v (by simp) n1126_4_1t10
private theorem n1126_3_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨397303903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_4_0j10 n1126_4_1j10
private theorem n1126_3_1j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨397303903,707788800,by decide,by decide⟩ : ℚ) (⟨367897,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_3_1v (by simp) n1126_3_1t10
private theorem n1126_2_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨367897,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_3_0j10 n1126_3_1j10
private theorem n1126_2_1j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨367897,655360,by decide,by decide⟩ : ℚ) (⟨6209047,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_2_1v (by simp) n1126_2_1t10
private theorem n1126_1_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨6209047,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_2_0j10 n1126_2_1j10
private theorem n1126_2_2j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨6209047,11059200,by decide,by decide⟩ : ℚ) (⟨49678741,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_2_2v (by simp) n1126_2_2t10
private theorem n1126_3_6j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨49678741,88473600,by decide,by decide⟩ : ℚ) (⟨15898225,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_3_6v (by simp) n1126_3_6t10
private theorem n1126_4_14j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨15898225,28311552,by decide,by decide⟩ : ℚ) (⟨3179748241,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_4_14v (by simp) n1126_4_14t10
private theorem n1126_5_30j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3179748241,5662310400,by decide,by decide⟩ : ℚ) (⟨25438399777,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_5_30v (by simp) n1126_5_30t10
private theorem n1126_5_31j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨25438399777,45298483200,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1126_5_31v (by simp) n1126_5_31t10
private theorem n1126_4_15j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3179748241,5662310400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_5_30j10 n1126_5_31j10
private theorem n1126_3_7j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨15898225,28311552,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_4_14j10 n1126_4_15j10
private theorem n1126_2_3j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨49678741,88473600,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_3_6j10 n1126_3_7j10
private theorem n1126_1_1j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨6209047,11059200,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_2_2j10 n1126_2_3j10
private theorem n1126_0_0j10 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1126_1_0j10 n1126_1_1j10
private theorem n1126_0_0j4 : SpanFeatureComponent (atomOwner ⟨1126,by decide⟩) 112 (⟨3031,5400,by decide,by decide⟩ : ℚ) (⟨28753,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1126_valid endpointValue1127_valid endpointPass1126_4
theorem atomReplay1126 : Numerics.SpanFeatureBounds (atomOwner ⟨1126,by decide⟩) (atomSpan ⟨1126,by decide⟩) (atomLeft ⟨1126,by decide⟩) (atomRight ⟨1126,by decide⟩) := by
  have hs : atomSpan ⟨1126,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1126,by decide⟩ = (⟨3031,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1126,by decide⟩ = (⟨28753,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1126_0_0j0
  · exact n1126_0_0j1
  · exact n1126_0_0j2
  · exact n1126_0_0j3
  · exact n1126_0_0j4
  · exact n1126_0_0j5
  · exact n1126_0_0j6
  · exact n1126_0_0j7
  · exact n1126_0_0j8
  · exact n1126_0_0j9
  · exact n1126_0_0j10
private theorem n1127_0_0j0 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t0
private theorem n1127_0_0j1 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t1
private theorem n1127_0_0j2 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t2
private theorem n1127_0_0j3 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t3
private theorem n1127_0_0j5 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t5
private theorem n1127_0_0j6 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1127_0_0v (fun _ => activeSpan112) n1127_0_0t6
private theorem n1127_0_0j7 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t7
private theorem n1127_0_0j8 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t8
private theorem n1127_0_0j9 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_0_0v (by simp) n1127_0_0t9
private theorem n1127_5_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨5087845843,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_5_0v (by simp) n1127_5_0t10
private theorem n1127_5_1j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨5087845843,9059696640,by decide,by decide⟩ : ℚ) (⟨3179955599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_5_1v (by simp) n1127_5_1t10
private theorem n1127_4_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨3179955599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_5_0j10 n1127_5_1j10
private theorem n1127_4_1j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨3179955599,5662310400,by decide,by decide⟩ : ℚ) (⟨397507463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_4_1v (by simp) n1127_4_1t10
private theorem n1127_3_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨397507463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_4_0j10 n1127_4_1j10
private theorem n1127_3_1j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨397507463,707788800,by decide,by decide⟩ : ℚ) (⟨49691699,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_3_1v (by simp) n1127_3_1t10
private theorem n1127_2_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨49691699,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_3_0j10 n1127_3_1j10
private theorem n1127_2_1j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨49691699,88473600,by decide,by decide⟩ : ℚ) (⟨1242457,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_2_1v (by simp) n1127_2_1t10
private theorem n1127_1_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨1242457,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_2_0j10 n1127_2_1j10
private theorem n1127_2_2j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨1242457,2211840,by decide,by decide⟩ : ℚ) (⟨1840923,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_2_2v (by simp) n1127_2_2t10
private theorem n1127_3_6j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨1840923,3276800,by decide,by decide⟩ : ℚ) (⟨397666097,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_3_6v (by simp) n1127_3_6t10
private theorem n1127_4_14j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨397666097,707788800,by decide,by decide⟩ : ℚ) (⟨117830963,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_4_14v (by simp) n1127_4_14t10
private theorem n1127_5_30j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨117830963,209715200,by decide,by decide⟩ : ℚ) (⟨5090383501,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_5_30v (by simp) n1127_5_30t10
private theorem n1127_5_31j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨5090383501,9059696640,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1127_5_31v (by simp) n1127_5_31t10
private theorem n1127_4_15j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨117830963,209715200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_5_30j10 n1127_5_31j10
private theorem n1127_3_7j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨397666097,707788800,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_4_14j10 n1127_4_15j10
private theorem n1127_2_3j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨1840923,3276800,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_3_6j10 n1127_3_7j10
private theorem n1127_1_1j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨1242457,2211840,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_2_2j10 n1127_2_3j10
private theorem n1127_0_0j10 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1127_1_0j10 n1127_1_1j10
private theorem n1127_0_0j4 : SpanFeatureComponent (atomOwner ⟨1127,by decide⟩) 112 (⟨28753,51200,by decide,by decide⟩ : ℚ) (⟨97093,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1127_valid endpointValue1128_valid endpointPass1127_4
theorem atomReplay1127 : Numerics.SpanFeatureBounds (atomOwner ⟨1127,by decide⟩) (atomSpan ⟨1127,by decide⟩) (atomLeft ⟨1127,by decide⟩) (atomRight ⟨1127,by decide⟩) := by
  have hs : atomSpan ⟨1127,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1127,by decide⟩ = (⟨28753,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1127,by decide⟩ = (⟨97093,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1127_0_0j0
  · exact n1127_0_0j1
  · exact n1127_0_0j2
  · exact n1127_0_0j3
  · exact n1127_0_0j4
  · exact n1127_0_0j5
  · exact n1127_0_0j6
  · exact n1127_0_0j7
  · exact n1127_0_0j8
  · exact n1127_0_0j9
  · exact n1127_0_0j10
private theorem n1128_0_0j0 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t0
private theorem n1128_0_0j1 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t1
private theorem n1128_0_0j2 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t2
private theorem n1128_0_0j3 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t3
private theorem n1128_0_0j5 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t5
private theorem n1128_0_0j6 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1128_0_0v (fun _ => activeSpan112) n1128_0_0t6
private theorem n1128_0_0j7 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t7
private theorem n1128_0_0j8 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t8
private theorem n1128_0_0j9 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_0_0v (by simp) n1128_0_0t9
private theorem n1128_5_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨942695469,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_5_0v (by simp) n1128_5_0t10
private theorem n1128_5_1j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨942695469,1677721600,by decide,by decide⟩ : ℚ) (⟨3181651039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_5_1v (by simp) n1128_5_1t10
private theorem n1128_4_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨3181651039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_5_0j10 n1128_5_1j10
private theorem n1128_4_1j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨3181651039,5662310400,by decide,by decide⟩ : ℚ) (⟨2946073,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_4_1v (by simp) n1128_4_1t10
private theorem n1128_3_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨2946073,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_4_0j10 n1128_4_1j10
private theorem n1128_3_1j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨2946073,5242880,by decide,by decide⟩ : ℚ) (⟨49718359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_3_1v (by simp) n1128_3_1t10
private theorem n1128_2_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨49718359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_3_0j10 n1128_3_1j10
private theorem n1128_2_1j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨49718359,88473600,by decide,by decide⟩ : ℚ) (⟨230209,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_2_1v (by simp) n1128_2_1t10
private theorem n1128_1_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨230209,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_2_0j10 n1128_2_1j10
private theorem n1128_2_2j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨230209,409600,by decide,by decide⟩ : ℚ) (⟨9946393,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_2_2v (by simp) n1128_2_2t10
private theorem n1128_3_6j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨9946393,17694720,by decide,by decide⟩ : ℚ) (⟨14736411,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_3_6v (by simp) n1128_3_6t10
private theorem n1128_4_14j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨14736411,26214400,by decide,by decide⟩ : ℚ) (⟨3183174449,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_4_14v (by simp) n1128_4_14t10
private theorem n1128_5_30j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨3183174449,5662310400,by decide,by decide⟩ : ℚ) (⟨943179059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_5_30v (by simp) n1128_5_30t10
private theorem n1128_5_31j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨943179059,1677721600,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1128_5_31v (by simp) n1128_5_31t10
private theorem n1128_4_15j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨3183174449,5662310400,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_5_30j10 n1128_5_31j10
private theorem n1128_3_7j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨14736411,26214400,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_4_14j10 n1128_4_15j10
private theorem n1128_2_3j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨9946393,17694720,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_3_6j10 n1128_3_7j10
private theorem n1128_1_1j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨230209,409600,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_2_2j10 n1128_2_3j10
private theorem n1128_0_0j10 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1128_1_0j10 n1128_1_1j10
private theorem n1128_0_0j4 : SpanFeatureComponent (atomOwner ⟨1128,by decide⟩) 112 (⟨97093,172800,by decide,by decide⟩ : ℚ) (⟨777169,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1128_valid endpointValue1129_valid endpointPass1128_4
theorem atomReplay1128 : Numerics.SpanFeatureBounds (atomOwner ⟨1128,by decide⟩) (atomSpan ⟨1128,by decide⟩) (atomLeft ⟨1128,by decide⟩) (atomRight ⟨1128,by decide⟩) := by
  have hs : atomSpan ⟨1128,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1128,by decide⟩ = (⟨97093,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1128,by decide⟩ = (⟨777169,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1128_0_0j0
  · exact n1128_0_0j1
  · exact n1128_0_0j2
  · exact n1128_0_0j3
  · exact n1128_0_0j4
  · exact n1128_0_0j5
  · exact n1128_0_0j6
  · exact n1128_0_0j7
  · exact n1128_0_0j8
  · exact n1128_0_0j9
  · exact n1128_0_0j10
private theorem n1129_0_0j0 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t0
private theorem n1129_0_0j1 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t1
private theorem n1129_0_0j2 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t2
private theorem n1129_0_0j3 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t3
private theorem n1129_0_0j5 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t5
private theorem n1129_0_0j6 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1129_0_0v (fun _ => activeSpan112) n1129_0_0t6
private theorem n1129_0_0j7 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t7
private theorem n1129_0_0j8 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t8
private theorem n1129_0_0j9 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_0_0v (by simp) n1129_0_0t9
private theorem n1129_5_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨25466713183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_5_0v (by simp) n1129_5_0t10
private theorem n1129_5_1j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨25466713183,45298483200,by decide,by decide⟩ : ℚ) (⟨23580697,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_5_1v (by simp) n1129_5_1t10
private theorem n1129_4_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨23580697,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_5_0j10 n1129_5_1j10
private theorem n1129_4_1j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨23580697,41943040,by decide,by decide⟩ : ℚ) (⟨397938007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_4_1v (by simp) n1129_4_1t10
private theorem n1129_3_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨397938007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_4_0j10 n1129_4_1j10
private theorem n1129_3_1j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨397938007,707788800,by decide,by decide⟩ : ℚ) (⟨1842433,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_3_1v (by simp) n1129_3_1t10
private theorem n1129_2_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨1842433,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_3_0j10 n1129_3_1j10
private theorem n1129_2_1j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨1842433,3276800,by decide,by decide⟩ : ℚ) (⟨6219073,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_2_1v (by simp) n1129_2_1t10
private theorem n1129_1_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨6219073,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_2_0j10 n1129_2_1j10
private theorem n1129_2_2j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨6219073,11059200,by decide,by decide⟩ : ℚ) (⟨49759489,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_2_2v (by simp) n1129_2_2t10
private theorem n1129_3_6j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨49759489,88473600,by decide,by decide⟩ : ℚ) (⟨398103553,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_3_6v (by simp) n1129_3_6t10
private theorem n1129_4_14j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨398103553,707788800,by decide,by decide⟩ : ℚ) (⟨3184939009,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_4_14v (by simp) n1129_4_14t10
private theorem n1129_5_30j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨3184939009,5662310400,by decide,by decide⟩ : ℚ) (⟨25479954433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_5_30v (by simp) n1129_5_30t10
private theorem n1129_5_31j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨25479954433,45298483200,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1129_5_31v (by simp) n1129_5_31t10
private theorem n1129_4_15j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨3184939009,5662310400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_5_30j10 n1129_5_31j10
private theorem n1129_3_7j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨398103553,707788800,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_4_14j10 n1129_4_15j10
private theorem n1129_2_3j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨49759489,88473600,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_3_6j10 n1129_3_7j10
private theorem n1129_1_1j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨6219073,11059200,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_2_2j10 n1129_2_3j10
private theorem n1129_0_0j10 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1129_1_0j10 n1129_1_1j10
private theorem n1129_0_0j4 : SpanFeatureComponent (atomOwner ⟨1129,by decide⟩) 112 (⟨777169,1382400,by decide,by decide⟩ : ℚ) (⟨9,16,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1129_valid endpointValue1130_valid endpointPass1129_4
theorem atomReplay1129 : Numerics.SpanFeatureBounds (atomOwner ⟨1129,by decide⟩) (atomSpan ⟨1129,by decide⟩) (atomLeft ⟨1129,by decide⟩) (atomRight ⟨1129,by decide⟩) := by
  have hs : atomSpan ⟨1129,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1129,by decide⟩ = (⟨777169,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1129,by decide⟩ = (⟨9,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1129_0_0j0
  · exact n1129_0_0j1
  · exact n1129_0_0j2
  · exact n1129_0_0j3
  · exact n1129_0_0j4
  · exact n1129_0_0j5
  · exact n1129_0_0j6
  · exact n1129_0_0j7
  · exact n1129_0_0j8
  · exact n1129_0_0j9
  · exact n1129_0_0j10
private theorem n1130_0_0j0 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t0
private theorem n1130_0_0j1 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t1
private theorem n1130_0_0j2 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t2
private theorem n1130_0_0j3 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t3
private theorem n1130_0_0j5 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t5
private theorem n1130_0_0j6 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1130_0_0v (fun _ => activeSpan112) n1130_0_0t6
private theorem n1130_0_0j7 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t7
private theorem n1130_0_0j8 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t8
private theorem n1130_0_0j9 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_0_0v (by simp) n1130_0_0t9
private theorem n1130_5_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨25480839167,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_5_0v (by simp) n1130_5_0t10
private theorem n1130_5_1j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨25480839167,45298483200,by decide,by decide⟩ : ℚ) (⟨3185160191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_5_1v (by simp) n1130_5_1t10
private theorem n1130_4_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨3185160191,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_5_0j10 n1130_5_1j10
private theorem n1130_4_1j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨3185160191,5662310400,by decide,by decide⟩ : ℚ) (⟨398158847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_4_1v (by simp) n1130_4_1t10
private theorem n1130_3_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨398158847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_4_0j10 n1130_4_1j10
private theorem n1130_3_1j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨398158847,707788800,by decide,by decide⟩ : ℚ) (⟨49773311,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_3_1v (by simp) n1130_3_1t10
private theorem n1130_2_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨49773311,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_3_0j10 n1130_3_1j10
private theorem n1130_2_1j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨49773311,88473600,by decide,by decide⟩ : ℚ) (⟨6222527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_2_1v (by simp) n1130_2_1t10
private theorem n1130_1_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨6222527,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_2_0j10 n1130_2_1j10
private theorem n1130_2_2j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨6222527,11059200,by decide,by decide⟩ : ℚ) (⟨1843967,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_2_2v (by simp) n1130_2_2t10
private theorem n1130_3_6j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨1843967,3276800,by decide,by decide⟩ : ℚ) (⟨398324393,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_3_6v (by simp) n1130_3_6t10
private theorem n1130_4_14j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨398324393,707788800,by decide,by decide⟩ : ℚ) (⟨23605223,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_4_14v (by simp) n1130_4_14t10
private theorem n1130_5_30j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨23605223,41943040,by decide,by decide⟩ : ℚ) (⟨25494080417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_5_30v (by simp) n1130_5_30t10
private theorem n1130_5_31j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨25494080417,45298483200,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1130_5_31v (by simp) n1130_5_31t10
private theorem n1130_4_15j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨23605223,41943040,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_5_30j10 n1130_5_31j10
private theorem n1130_3_7j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨398324393,707788800,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_4_14j10 n1130_4_15j10
private theorem n1130_2_3j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨1843967,3276800,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_3_6j10 n1130_3_7j10
private theorem n1130_1_1j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨6222527,11059200,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_2_2j10 n1130_2_3j10
private theorem n1130_0_0j10 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1130_1_0j10 n1130_1_1j10
private theorem n1130_0_0j4 : SpanFeatureComponent (atomOwner ⟨1130,by decide⟩) 112 (⟨9,16,by decide,by decide⟩ : ℚ) (⟨778031,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1130_valid endpointValue1131_valid endpointPass1130_4
theorem atomReplay1130 : Numerics.SpanFeatureBounds (atomOwner ⟨1130,by decide⟩) (atomSpan ⟨1130,by decide⟩) (atomLeft ⟨1130,by decide⟩) (atomRight ⟨1130,by decide⟩) := by
  have hs : atomSpan ⟨1130,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1130,by decide⟩ = (⟨9,16,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1130,by decide⟩ = (⟨778031,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1130_0_0j0
  · exact n1130_0_0j1
  · exact n1130_0_0j2
  · exact n1130_0_0j3
  · exact n1130_0_0j4
  · exact n1130_0_0j5
  · exact n1130_0_0j6
  · exact n1130_0_0j7
  · exact n1130_0_0j8
  · exact n1130_0_0j9
  · exact n1130_0_0j10
private theorem n1131_0_0j0 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t0
private theorem n1131_0_0j1 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t1
private theorem n1131_0_0j2 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t2
private theorem n1131_0_0j3 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t3
private theorem n1131_0_0j5 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t5
private theorem n1131_0_0j6 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1131_0_0v (fun _ => activeSpan112) n1131_0_0t6
private theorem n1131_0_0j7 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t7
private theorem n1131_0_0j8 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t8
private theorem n1131_0_0j9 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_0_0v (by simp) n1131_0_0t9
private theorem n1131_5_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨944257741,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_5_0v (by simp) n1131_5_0t10
private theorem n1131_5_1j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨944257741,1677721600,by decide,by decide⟩ : ℚ) (⟨3186924751,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_5_1v (by simp) n1131_5_1t10
private theorem n1131_4_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨3186924751,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_5_0j10 n1131_5_1j10
private theorem n1131_4_1j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨3186924751,5662310400,by decide,by decide⟩ : ℚ) (⟨14754789,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_4_1v (by simp) n1131_4_1t10
private theorem n1131_3_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨14754789,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_4_0j10 n1131_4_1j10
private theorem n1131_3_1j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨14754789,26214400,by decide,by decide⟩ : ℚ) (⟨9960167,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_3_1v (by simp) n1131_3_1t10
private theorem n1131_2_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨9960167,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_3_0j10 n1131_3_1j10
private theorem n1131_2_1j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨9960167,17694720,by decide,by decide⟩ : ℚ) (⟨230591,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_2_1v (by simp) n1131_2_1t10
private theorem n1131_1_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨230591,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_2_0j10 n1131_2_1j10
private theorem n1131_2_2j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨230591,409600,by decide,by decide⟩ : ℚ) (⟨49814441,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_2_2v (by simp) n1131_2_2t10
private theorem n1131_3_6j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨49814441,88473600,by decide,by decide⟩ : ℚ) (⟨2952167,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_3_6v (by simp) n1131_3_6t10
private theorem n1131_4_14j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨2952167,5242880,by decide,by decide⟩ : ℚ) (⟨3188448161,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_4_14v (by simp) n1131_4_14t10
private theorem n1131_5_30j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨3188448161,5662310400,by decide,by decide⟩ : ℚ) (⟨944741331,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_5_30v (by simp) n1131_5_30t10
private theorem n1131_5_31j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨944741331,1677721600,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1131_5_31v (by simp) n1131_5_31t10
private theorem n1131_4_15j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨3188448161,5662310400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_5_30j10 n1131_5_31j10
private theorem n1131_3_7j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨2952167,5242880,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_4_14j10 n1131_4_15j10
private theorem n1131_2_3j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨49814441,88473600,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_3_6j10 n1131_3_7j10
private theorem n1131_1_1j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨230591,409600,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_2_2j10 n1131_2_3j10
private theorem n1131_0_0j10 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1131_1_0j10 n1131_1_1j10
private theorem n1131_0_0j4 : SpanFeatureComponent (atomOwner ⟨1131,by decide⟩) 112 (⟨778031,1382400,by decide,by decide⟩ : ℚ) (⟨97307,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1131_valid endpointValue1132_valid endpointPass1131_4
theorem atomReplay1131 : Numerics.SpanFeatureBounds (atomOwner ⟨1131,by decide⟩) (atomSpan ⟨1131,by decide⟩) (atomLeft ⟨1131,by decide⟩) (atomRight ⟨1131,by decide⟩) := by
  have hs : atomSpan ⟨1131,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1131,by decide⟩ = (⟨778031,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1131,by decide⟩ = (⟨97307,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1131_0_0j0
  · exact n1131_0_0j1
  · exact n1131_0_0j2
  · exact n1131_0_0j3
  · exact n1131_0_0j4
  · exact n1131_0_0j5
  · exact n1131_0_0j6
  · exact n1131_0_0j7
  · exact n1131_0_0j8
  · exact n1131_0_0j9
  · exact n1131_0_0j10
private theorem n1132_0_0j0 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t0
private theorem n1132_0_0j1 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t1
private theorem n1132_0_0j2 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t2
private theorem n1132_0_0j3 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t3
private theorem n1132_0_0j5 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t5
private theorem n1132_0_0j6 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1132_0_0v (fun _ => activeSpan112) n1132_0_0t6
private theorem n1132_0_0j7 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t7
private theorem n1132_0_0j8 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t8
private theorem n1132_0_0j9 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_0_0v (by simp) n1132_0_0t9
private theorem n1132_5_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨5101775219,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_5_0v (by simp) n1132_5_0t10
private theorem n1132_5_1j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨5101775219,9059696640,by decide,by decide⟩ : ℚ) (⟨118098637,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_5_1v (by simp) n1132_5_1t10
private theorem n1132_4_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨118098637,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_5_0j10 n1132_5_1j10
private theorem n1132_4_1j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨118098637,209715200,by decide,by decide⟩ : ℚ) (⟨398596303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_4_1v (by simp) n1132_4_1t10
private theorem n1132_3_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨398596303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_4_0j10 n1132_4_1j10
private theorem n1132_3_1j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨398596303,707788800,by decide,by decide⟩ : ℚ) (⟨1845477,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_3_1v (by simp) n1132_3_1t10
private theorem n1132_2_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨1845477,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_3_0j10 n1132_3_1j10
private theorem n1132_2_1j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨1845477,3276800,by decide,by decide⟩ : ℚ) (⟨1245863,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_2_1v (by simp) n1132_2_1t10
private theorem n1132_1_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨1245863,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_2_0j10 n1132_2_1j10
private theorem n1132_2_2j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨1245863,2211840,by decide,by decide⟩ : ℚ) (⟨49841101,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_2_2v (by simp) n1132_2_2t10
private theorem n1132_3_6j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨49841101,88473600,by decide,by decide⟩ : ℚ) (⟨398754937,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_3_6v (by simp) n1132_3_6t10
private theorem n1132_4_14j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨398754937,707788800,by decide,by decide⟩ : ℚ) (⟨3190143601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_4_14v (by simp) n1132_4_14t10
private theorem n1132_5_30j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨3190143601,5662310400,by decide,by decide⟩ : ℚ) (⟨5104312877,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_5_30v (by simp) n1132_5_30t10
private theorem n1132_5_31j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨5104312877,9059696640,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1132_5_31v (by simp) n1132_5_31t10
private theorem n1132_4_15j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨3190143601,5662310400,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_5_30j10 n1132_5_31j10
private theorem n1132_3_7j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨398754937,707788800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_4_14j10 n1132_4_15j10
private theorem n1132_2_3j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨49841101,88473600,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_3_6j10 n1132_3_7j10
private theorem n1132_1_1j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨1245863,2211840,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_2_2j10 n1132_2_3j10
private theorem n1132_0_0j10 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1132_1_0j10 n1132_1_1j10
private theorem n1132_0_0j4 : SpanFeatureComponent (atomOwner ⟨1132,by decide⟩) 112 (⟨97307,172800,by decide,by decide⟩ : ℚ) (⟨28847,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1132_valid endpointValue1133_valid endpointPass1132_4
theorem atomReplay1132 : Numerics.SpanFeatureBounds (atomOwner ⟨1132,by decide⟩) (atomSpan ⟨1132,by decide⟩) (atomLeft ⟨1132,by decide⟩) (atomRight ⟨1132,by decide⟩) := by
  have hs : atomSpan ⟨1132,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1132,by decide⟩ = (⟨97307,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1132,by decide⟩ = (⟨28847,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1132_0_0j0
  · exact n1132_0_0j1
  · exact n1132_0_0j2
  · exact n1132_0_0j3
  · exact n1132_0_0j4
  · exact n1132_0_0j5
  · exact n1132_0_0j6
  · exact n1132_0_0j7
  · exact n1132_0_0j8
  · exact n1132_0_0j9
  · exact n1132_0_0j10
private theorem n1133_0_0j0 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t0
private theorem n1133_0_0j1 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t1
private theorem n1133_0_0j2 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t2
private theorem n1133_0_0j3 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t3
private theorem n1133_0_0j5 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t5
private theorem n1133_0_0j6 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1133_0_0v (fun _ => activeSpan112) n1133_0_0t6
private theorem n1133_0_0j7 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t7
private theorem n1133_0_0j8 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t8
private theorem n1133_0_0j9 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_0_0v (by simp) n1133_0_0t9
private theorem n1133_5_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨25522393823,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_5_0v (by simp) n1133_5_0t10
private theorem n1133_5_1j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨25522393823,45298483200,by decide,by decide⟩ : ℚ) (⟨3190350959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_5_1v (by simp) n1133_5_1t10
private theorem n1133_4_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨3190350959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_5_0j10 n1133_5_1j10
private theorem n1133_4_1j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨3190350959,5662310400,by decide,by decide⟩ : ℚ) (⟨15952271,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_4_1v (by simp) n1133_4_1t10
private theorem n1133_3_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨15952271,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_4_0j10 n1133_4_1j10
private theorem n1133_3_1j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨15952271,28311552,by decide,by decide⟩ : ℚ) (⟨49854059,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_3_1v (by simp) n1133_3_1t10
private theorem n1133_2_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨49854059,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_3_0j10 n1133_3_1j10
private theorem n1133_2_1j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨49854059,88473600,by decide,by decide⟩ : ℚ) (⟨6232553,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_2_1v (by simp) n1133_2_1t10
private theorem n1133_1_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨6232553,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_2_0j10 n1133_2_1j10
private theorem n1133_2_2j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨6232553,11059200,by decide,by decide⟩ : ℚ) (⟨369383,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_2_2v (by simp) n1133_2_2t10
private theorem n1133_3_6j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨369383,655360,by decide,by decide⟩ : ℚ) (⟨398958497,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_3_6v (by simp) n1133_3_6t10
private theorem n1133_4_14j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨398958497,707788800,by decide,by decide⟩ : ℚ) (⟨118213587,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_4_14v (by simp) n1133_4_14t10
private theorem n1133_5_30j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨118213587,209715200,by decide,by decide⟩ : ℚ) (⟨25534529153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_5_30v (by simp) n1133_5_30t10
private theorem n1133_5_31j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨25534529153,45298483200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1133_5_31v (by simp) n1133_5_31t10
private theorem n1133_4_15j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨118213587,209715200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_5_30j10 n1133_5_31j10
private theorem n1133_3_7j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨398958497,707788800,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_4_14j10 n1133_4_15j10
private theorem n1133_2_3j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨369383,655360,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_3_6j10 n1133_3_7j10
private theorem n1133_1_1j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨6232553,11059200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_2_2j10 n1133_2_3j10
private theorem n1133_0_0j10 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1133_1_0j10 n1133_1_1j10
private theorem n1133_0_0j4 : SpanFeatureComponent (atomOwner ⟨1133,by decide⟩) 112 (⟨28847,51200,by decide,by decide⟩ : ℚ) (⟨761,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1133_valid endpointValue1134_valid endpointPass1133_4
theorem atomReplay1133 : Numerics.SpanFeatureBounds (atomOwner ⟨1133,by decide⟩) (atomSpan ⟨1133,by decide⟩) (atomLeft ⟨1133,by decide⟩) (atomRight ⟨1133,by decide⟩) := by
  have hs : atomSpan ⟨1133,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1133,by decide⟩ = (⟨28847,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1133,by decide⟩ = (⟨761,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1133_0_0j0
  · exact n1133_0_0j1
  · exact n1133_0_0j2
  · exact n1133_0_0j3
  · exact n1133_0_0j4
  · exact n1133_0_0j5
  · exact n1133_0_0j6
  · exact n1133_0_0j7
  · exact n1133_0_0j8
  · exact n1133_0_0j9
  · exact n1133_0_0j10
private theorem n1134_0_0j0 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t0
private theorem n1134_0_0j1 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t1
private theorem n1134_0_0j2 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t2
private theorem n1134_0_0j3 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t3
private theorem n1134_0_0j5 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t5
private theorem n1134_0_0j6 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1134_0_0v (fun _ => activeSpan112) n1134_0_0t6
private theorem n1134_0_0j7 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t7
private theorem n1134_0_0j8 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t8
private theorem n1134_0_0j9 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_0_0v (by simp) n1134_0_0t9
private theorem n1134_5_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨945752429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_5_0v (by simp) n1134_5_0t10
private theorem n1134_5_1j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨945752429,1677721600,by decide,by decide⟩ : ℚ) (⟨638392691,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_5_1v (by simp) n1134_5_1t10
private theorem n1134_4_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨638392691,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_5_0j10 n1134_5_1j10
private theorem n1134_4_1j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨638392691,1132462080,by decide,by decide⟩ : ℚ) (⟨14778061,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_4_1v (by simp) n1134_4_1t10
private theorem n1134_3_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨14778061,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_4_0j10 n1134_4_1j10
private theorem n1134_3_1j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨14778061,26214400,by decide,by decide⟩ : ℚ) (⟨49878991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_3_1v (by simp) n1134_3_1t10
private theorem n1134_2_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨49878991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_3_0j10 n1134_3_1j10
private theorem n1134_2_1j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨49878991,88473600,by decide,by decide⟩ : ℚ) (⟨230949,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_2_1v (by simp) n1134_2_1t10
private theorem n1134_1_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨230949,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_2_0j10 n1134_2_1j10
private theorem n1134_2_2j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨230949,409600,by decide,by decide⟩ : ℚ) (⟨49890869,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_2_2v (by simp) n1134_2_2t10
private theorem n1134_3_6j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨49890869,88473600,by decide,by decide⟩ : ℚ) (⟨14783339,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_3_6v (by simp) n1134_3_6t10
private theorem n1134_4_14j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨14783339,26214400,by decide,by decide⟩ : ℚ) (⟨3193293329,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_4_14v (by simp) n1134_4_14t10
private theorem n1134_5_30j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨3193293329,5662310400,by decide,by decide⟩ : ℚ) (⟨946174579,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_5_30v (by simp) n1134_5_30t10
private theorem n1134_5_31j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨946174579,1677721600,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1134_5_31v (by simp) n1134_5_31t10
private theorem n1134_4_15j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨3193293329,5662310400,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_5_30j10 n1134_5_31j10
private theorem n1134_3_7j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨14783339,26214400,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_4_14j10 n1134_4_15j10
private theorem n1134_2_3j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨49890869,88473600,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_3_6j10 n1134_3_7j10
private theorem n1134_1_1j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨230949,409600,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_2_2j10 n1134_2_3j10
private theorem n1134_0_0j10 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1134_1_0j10 n1134_1_1j10
private theorem n1134_0_0j4 : SpanFeatureComponent (atomOwner ⟨1134,by decide⟩) 112 (⟨761,1350,by decide,by decide⟩ : ℚ) (⟨155927,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1134_valid endpointValue1135_valid endpointPass1134_4
theorem atomReplay1134 : Numerics.SpanFeatureBounds (atomOwner ⟨1134,by decide⟩) (atomSpan ⟨1134,by decide⟩) (atomLeft ⟨1134,by decide⟩) (atomRight ⟨1134,by decide⟩) := by
  have hs : atomSpan ⟨1134,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1134,by decide⟩ = (⟨761,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1134,by decide⟩ = (⟨155927,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1134_0_0j0
  · exact n1134_0_0j1
  · exact n1134_0_0j2
  · exact n1134_0_0j3
  · exact n1134_0_0j4
  · exact n1134_0_0j5
  · exact n1134_0_0j6
  · exact n1134_0_0j7
  · exact n1134_0_0j8
  · exact n1134_0_0j9
  · exact n1134_0_0j10
private theorem n1135_0_0j0 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t0
private theorem n1135_0_0j1 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t1
private theorem n1135_0_0j2 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t2
private theorem n1135_0_0j3 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t3
private theorem n1135_0_0j5 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t5
private theorem n1135_0_0j6 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1135_0_0v (fun _ => activeSpan112) n1135_0_0t6
private theorem n1135_0_0j7 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t7
private theorem n1135_0_0j8 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t8
private theorem n1135_0_0j9 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_0_0v (by simp) n1135_0_0t9
private theorem n1135_5_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨25547444767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_5_0v (by simp) n1135_5_0t10
private theorem n1135_5_1j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨25547444767,45298483200,by decide,by decide⟩ : ℚ) (⟨118276893,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_5_1v (by simp) n1135_5_1t10
private theorem n1135_4_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨118276893,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_5_0j10 n1135_5_1j10
private theorem n1135_4_1j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨118276893,209715200,by decide,by decide⟩ : ℚ) (⟨399195847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_4_1v (by simp) n1135_4_1t10
private theorem n1135_3_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨399195847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_4_0j10 n1135_4_1j10
private theorem n1135_3_1j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨399195847,707788800,by decide,by decide⟩ : ℚ) (⟨1848233,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_3_1v (by simp) n1135_3_1t10
private theorem n1135_2_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨1848233,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_3_0j10 n1135_3_1j10
private theorem n1135_2_1j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨1848233,3276800,by decide,by decide⟩ : ℚ) (⟨6238477,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_2_1v (by simp) n1135_2_1t10
private theorem n1135_1_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨6238477,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_2_0j10 n1135_2_1j10
private theorem n1135_2_2j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨6238477,11059200,by decide,by decide⟩ : ℚ) (⟨49913209,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_2_2v (by simp) n1135_2_2t10
private theorem n1135_3_6j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨49913209,88473600,by decide,by decide⟩ : ℚ) (⟨399326833,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_3_6v (by simp) n1135_3_6t10
private theorem n1135_4_14j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨399326833,707788800,by decide,by decide⟩ : ℚ) (⟨638939693,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_4_14v (by simp) n1135_4_14t10
private theorem n1135_5_30j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨638939693,1132462080,by decide,by decide⟩ : ℚ) (⟨25557921217,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_5_30v (by simp) n1135_5_30t10
private theorem n1135_5_31j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨25557921217,45298483200,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1135_5_31v (by simp) n1135_5_31t10
private theorem n1135_4_15j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨638939693,1132462080,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_5_30j10 n1135_5_31j10
private theorem n1135_3_7j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨399326833,707788800,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_4_14j10 n1135_4_15j10
private theorem n1135_2_3j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨49913209,88473600,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_3_6j10 n1135_3_7j10
private theorem n1135_1_1j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨6238477,11059200,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_2_2j10 n1135_2_3j10
private theorem n1135_0_0j10 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1135_1_0j10 n1135_1_1j10
private theorem n1135_0_0j4 : SpanFeatureComponent (atomOwner ⟨1135,by decide⟩) 112 (⟨155927,276480,by decide,by decide⟩ : ℚ) (⟨3611,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1135_valid endpointValue1136_valid endpointPass1135_4
theorem atomReplay1135 : Numerics.SpanFeatureBounds (atomOwner ⟨1135,by decide⟩) (atomSpan ⟨1135,by decide⟩) (atomLeft ⟨1135,by decide⟩) (atomRight ⟨1135,by decide⟩) := by
  have hs : atomSpan ⟨1135,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1135,by decide⟩ = (⟨155927,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1135,by decide⟩ = (⟨3611,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1135_0_0j0
  · exact n1135_0_0j1
  · exact n1135_0_0j2
  · exact n1135_0_0j3
  · exact n1135_0_0j4
  · exact n1135_0_0j5
  · exact n1135_0_0j6
  · exact n1135_0_0j7
  · exact n1135_0_0j8
  · exact n1135_0_0j9
  · exact n1135_0_0j10
private theorem n1136_0_0j0 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t0
private theorem n1136_0_0j1 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t1
private theorem n1136_0_0j2 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t2
private theorem n1136_0_0j3 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t3
private theorem n1136_0_0j5 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t5
private theorem n1136_0_0j6 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1136_0_0v (fun _ => activeSpan112) n1136_0_0t6
private theorem n1136_0_0j7 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t7
private theorem n1136_0_0j8 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t8
private theorem n1136_0_0j9 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_0_0v (by simp) n1136_0_0t9
private theorem n1136_5_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨25558584767,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_5_0v (by simp) n1136_5_0t10
private theorem n1136_5_1j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨25558584767,45298483200,by decide,by decide⟩ : ℚ) (⟨3194864351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_5_1v (by simp) n1136_5_1t10
private theorem n1136_4_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨3194864351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_5_0j10 n1136_5_1j10
private theorem n1136_4_1j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3194864351,5662310400,by decide,by decide⟩ : ℚ) (⟨399368303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_4_1v (by simp) n1136_4_1t10
private theorem n1136_3_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨399368303,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_4_0j10 n1136_4_1j10
private theorem n1136_3_1j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨399368303,707788800,by decide,by decide⟩ : ℚ) (⟨1996943,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_3_1v (by simp) n1136_3_1t10
private theorem n1136_2_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨1996943,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_3_0j10 n1136_3_1j10
private theorem n1136_2_1j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨1996943,3538944,by decide,by decide⟩ : ℚ) (⟨6241067,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_2_1v (by simp) n1136_2_1t10
private theorem n1136_1_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨6241067,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_2_0j10 n1136_2_1j10
private theorem n1136_2_2j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨6241067,11059200,by decide,by decide⟩ : ℚ) (⟨1849383,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_2_2v (by simp) n1136_2_2t10
private theorem n1136_3_6j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨1849383,3276800,by decide,by decide⟩ : ℚ) (⟨79897093,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_3_6v (by simp) n1136_3_6t10
private theorem n1136_4_14j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨79897093,141557760,by decide,by decide⟩ : ℚ) (⟨118368803,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_4_14v (by simp) n1136_4_14t10
private theorem n1136_5_30j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨118368803,209715200,by decide,by decide⟩ : ℚ) (⟨25567955297,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_5_30v (by simp) n1136_5_30t10
private theorem n1136_5_31j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨25567955297,45298483200,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1136_5_31v (by simp) n1136_5_31t10
private theorem n1136_4_15j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨118368803,209715200,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_5_30j10 n1136_5_31j10
private theorem n1136_3_7j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨79897093,141557760,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_4_14j10 n1136_4_15j10
private theorem n1136_2_3j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨1849383,3276800,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_3_6j10 n1136_3_7j10
private theorem n1136_1_1j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨6241067,11059200,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_2_2j10 n1136_2_3j10
private theorem n1136_0_0j10 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1136_1_0j10 n1136_1_1j10
private theorem n1136_0_0j4 : SpanFeatureComponent (atomOwner ⟨1136,by decide⟩) 112 (⟨3611,6400,by decide,by decide⟩ : ℚ) (⟨780281,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1136_valid endpointValue1137_valid endpointPass1136_4
theorem atomReplay1136 : Numerics.SpanFeatureBounds (atomOwner ⟨1136,by decide⟩) (atomSpan ⟨1136,by decide⟩) (atomLeft ⟨1136,by decide⟩) (atomRight ⟨1136,by decide⟩) := by
  have hs : atomSpan ⟨1136,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1136,by decide⟩ = (⟨3611,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1136,by decide⟩ = (⟨780281,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1136_0_0j0
  · exact n1136_0_0j1
  · exact n1136_0_0j2
  · exact n1136_0_0j3
  · exact n1136_0_0j4
  · exact n1136_0_0j5
  · exact n1136_0_0j6
  · exact n1136_0_0j7
  · exact n1136_0_0j8
  · exact n1136_0_0j9
  · exact n1136_0_0j10
private theorem n1137_0_0j0 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t0
private theorem n1137_0_0j1 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t1
private theorem n1137_0_0j2 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t2
private theorem n1137_0_0j3 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t3
private theorem n1137_0_0j5 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t5
private theorem n1137_0_0j6 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1137_0_0v (fun _ => activeSpan112) n1137_0_0t6
private theorem n1137_0_0j7 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t7
private theorem n1137_0_0j8 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t8
private theorem n1137_0_0j9 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_0_0v (by simp) n1137_0_0t9
private theorem n1137_5_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨37879317,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_5_0v (by simp) n1137_5_0t10
private theorem n1137_5_1j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨37879317,67108864,by decide,by decide⟩ : ℚ) (⟨3196103599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_5_1v (by simp) n1137_5_1t10
private theorem n1137_4_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3196103599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_5_0j10 n1137_5_1j10
private theorem n1137_4_1j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨3196103599,5662310400,by decide,by decide⟩ : ℚ) (⟨14797109,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_4_1v (by simp) n1137_4_1t10
private theorem n1137_3_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨14797109,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_4_0j10 n1137_4_1j10
private theorem n1137_3_1j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨14797109,26214400,by decide,by decide⟩ : ℚ) (⟨49942459,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_3_1v (by simp) n1137_3_1t10
private theorem n1137_2_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨49942459,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_3_0j10 n1137_3_1j10
private theorem n1137_2_1j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨49942459,88473600,by decide,by decide⟩ : ℚ) (⟨46247,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_2_1v (by simp) n1137_2_1t10
private theorem n1137_1_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨46247,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_2_0j10 n1137_2_1j10
private theorem n1137_2_2j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨46247,81920,by decide,by decide⟩ : ℚ) (⟨49950881,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_2_2v (by simp) n1137_2_2t10
private theorem n1137_3_6j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨49950881,88473600,by decide,by decide⟩ : ℚ) (⟨14800851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_3_6v (by simp) n1137_3_6t10
private theorem n1137_4_14j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨14800851,26214400,by decide,by decide⟩ : ℚ) (⟨3197046401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_4_14v (by simp) n1137_4_14t10
private theorem n1137_5_30j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨3197046401,5662310400,by decide,by decide⟩ : ℚ) (⟨189456439,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_5_30v (by simp) n1137_5_30t10
private theorem n1137_5_31j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨189456439,335544320,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1137_5_31v (by simp) n1137_5_31t10
private theorem n1137_4_15j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨3197046401,5662310400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_5_30j10 n1137_5_31j10
private theorem n1137_3_7j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨14800851,26214400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_4_14j10 n1137_4_15j10
private theorem n1137_2_3j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨49950881,88473600,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_3_6j10 n1137_3_7j10
private theorem n1137_1_1j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨46247,81920,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_2_2j10 n1137_2_3j10
private theorem n1137_0_0j10 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1137_1_0j10 n1137_1_1j10
private theorem n1137_0_0j4 : SpanFeatureComponent (atomOwner ⟨1137,by decide⟩) 112 (⟨780281,1382400,by decide,by decide⟩ : ℚ) (⟨3049,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1137_valid endpointValue1138_valid endpointPass1137_4
theorem atomReplay1137 : Numerics.SpanFeatureBounds (atomOwner ⟨1137,by decide⟩) (atomSpan ⟨1137,by decide⟩) (atomLeft ⟨1137,by decide⟩) (atomRight ⟨1137,by decide⟩) := by
  have hs : atomSpan ⟨1137,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1137,by decide⟩ = (⟨780281,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1137,by decide⟩ = (⟨3049,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1137_0_0j0
  · exact n1137_0_0j1
  · exact n1137_0_0j2
  · exact n1137_0_0j3
  · exact n1137_0_0j4
  · exact n1137_0_0j5
  · exact n1137_0_0j6
  · exact n1137_0_0j7
  · exact n1137_0_0j8
  · exact n1137_0_0j9
  · exact n1137_0_0j10
private theorem n1138_0_0j0 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t0
private theorem n1138_0_0j1 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t1
private theorem n1138_0_0j2 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t2
private theorem n1138_0_0j3 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t3
private theorem n1138_0_0j5 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t5
private theorem n1138_0_0j6 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1138_0_0v (fun _ => activeSpan112) n1138_0_0t6
private theorem n1138_0_0j7 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t7
private theorem n1138_0_0j8 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t8
private theorem n1138_0_0j9 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_0_0v (by simp) n1138_0_0t9
private theorem n1138_6_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨25577110783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_6_0v (by simp) n1138_6_0t10
private theorem n1138_6_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨25577110783,45298483200,by decide,by decide⟩ : ℚ) (⟨118413677,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_6_1v (by simp) n1138_6_1t10
private theorem n1138_5_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨118413677,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_6_0j10 n1138_6_1j10
private theorem n1138_5_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨118413677,209715200,by decide,by decide⟩ : ℚ) (⟨79930739,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_5_1v (by simp) n1138_5_1t10
private theorem n1138_4_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨79930739,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_5_0j10 n1138_5_1j10
private theorem n1138_4_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨79930739,141557760,by decide,by decide⟩ : ℚ) (⟨1850317,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_4_1v (by simp) n1138_4_1t10
private theorem n1138_3_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨1850317,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_4_0j10 n1138_4_1j10
private theorem n1138_3_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨1850317,3276800,by decide,by decide⟩ : ℚ) (⟨6245263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_3_1v (by simp) n1138_3_1t10
private theorem n1138_2_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨6245263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_3_0j10 n1138_3_1j10
private theorem n1138_2_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨6245263,11059200,by decide,by decide⟩ : ℚ) (⟨28917,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_2_1v (by simp) n1138_2_1t10
private theorem n1138_1_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨28917,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_2_0j10 n1138_2_1j10
private theorem n1138_2_2j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨28917,51200,by decide,by decide⟩ : ℚ) (⟨6246773,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_2_2v (by simp) n1138_2_2t10
private theorem n1138_3_6j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨6246773,11059200,by decide,by decide⟩ : ℚ) (⟨1850987,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_3_6v (by simp) n1138_3_6t10
private theorem n1138_4_14j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨1850987,3276800,by decide,by decide⟩ : ℚ) (⟨399822353,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_4_14v (by simp) n1138_4_14t10
private theorem n1138_5_30j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨399822353,707788800,by decide,by decide⟩ : ℚ) (⟨118467187,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_5_30v (by simp) n1138_5_30t10
private theorem n1138_6_62j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨118467187,209715200,by decide,by decide⟩ : ℚ) (⟨25589050433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_6_62v (by simp) n1138_6_62t10
private theorem n1138_6_63j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨25589050433,45298483200,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1138_6_63v (by simp) n1138_6_63t10
private theorem n1138_5_31j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨118467187,209715200,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_6_62j10 n1138_6_63j10
private theorem n1138_4_15j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨399822353,707788800,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_5_30j10 n1138_5_31j10
private theorem n1138_3_7j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨1850987,3276800,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_4_14j10 n1138_4_15j10
private theorem n1138_2_3j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨6246773,11059200,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_3_6j10 n1138_3_7j10
private theorem n1138_1_1j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨28917,51200,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_2_2j10 n1138_2_3j10
private theorem n1138_0_0j10 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1138_1_0j10 n1138_1_1j10
private theorem n1138_0_0j4 : SpanFeatureComponent (atomOwner ⟨1138,by decide⟩) 112 (⟨3049,5400,by decide,by decide⟩ : ℚ) (⟨19523,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1138_valid endpointValue1139_valid endpointPass1138_4
theorem atomReplay1138 : Numerics.SpanFeatureBounds (atomOwner ⟨1138,by decide⟩) (atomSpan ⟨1138,by decide⟩) (atomLeft ⟨1138,by decide⟩) (atomRight ⟨1138,by decide⟩) := by
  have hs : atomSpan ⟨1138,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1138,by decide⟩ = (⟨3049,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1138,by decide⟩ = (⟨19523,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1138_0_0j0
  · exact n1138_0_0j1
  · exact n1138_0_0j2
  · exact n1138_0_0j3
  · exact n1138_0_0j4
  · exact n1138_0_0j5
  · exact n1138_0_0j6
  · exact n1138_0_0j7
  · exact n1138_0_0j8
  · exact n1138_0_0j9
  · exact n1138_0_0j10
private theorem n1139_0_0j0 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t0
private theorem n1139_0_0j1 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t1
private theorem n1139_0_0j2 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t2
private theorem n1139_0_0j3 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t3
private theorem n1139_0_0j5 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t5
private theorem n1139_0_0j6 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes112) n1139_0_0v (fun _ => activeSpan112) n1139_0_0t6
private theorem n1139_0_0j7 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t7
private theorem n1139_0_0j8 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t8
private theorem n1139_0_0j9 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_0_0v (by simp) n1139_0_0t9
private theorem n1139_6_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨947752621,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_6_0v (by simp) n1139_6_0t10
private theorem n1139_6_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨947752621,1677721600,by decide,by decide⟩ : ℚ) (⟨3198681631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_6_1v (by simp) n1139_6_1t10
private theorem n1139_5_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨3198681631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_6_0j10 n1139_6_1j10
private theorem n1139_5_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨3198681631,5662310400,by decide,by decide⟩ : ℚ) (⟨14808861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_5_1v (by simp) n1139_5_1t10
private theorem n1139_4_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨14808861,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_5_0j10 n1139_5_1j10
private theorem n1139_4_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨14808861,26214400,by decide,by decide⟩ : ℚ) (⟨49980871,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_4_1v (by simp) n1139_4_1t10
private theorem n1139_3_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨49980871,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_4_0j10 n1139_4_1j10
private theorem n1139_3_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨49980871,88473600,by decide,by decide⟩ : ℚ) (⟨231401,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_3_1v (by simp) n1139_3_1t10
private theorem n1139_2_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨231401,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_3_0j10 n1139_3_1j10
private theorem n1139_2_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨231401,409600,by decide,by decide⟩ : ℚ) (⟨781021,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_2_1v (by simp) n1139_2_1t10
private theorem n1139_1_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨781021,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_2_0j10 n1139_2_1j10
private theorem n1139_2_2j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨781021,1382400,by decide,by decide⟩ : ℚ) (⟨6248377,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_2_2v (by simp) n1139_2_2t10
private theorem n1139_3_6j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨6248377,11059200,by decide,by decide⟩ : ℚ) (⟨49987441,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_3_6v (by simp) n1139_3_6t10
private theorem n1139_4_14j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨49987441,88473600,by decide,by decide⟩ : ℚ) (⟨79980077,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_4_14v (by simp) n1139_4_14t10
private theorem n1139_4_15j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨79980077,141557760,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1139_4_15v (by simp) n1139_4_15t10
private theorem n1139_3_7j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨49987441,88473600,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_4_14j10 n1139_4_15j10
private theorem n1139_2_3j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨6248377,11059200,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_3_6j10 n1139_3_7j10
private theorem n1139_1_1j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨781021,1382400,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_2_2j10 n1139_2_3j10
private theorem n1139_0_0j10 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1139_1_0j10 n1139_1_1j10
private theorem n1139_0_0j4 : SpanFeatureComponent (atomOwner ⟨1139,by decide⟩) 112 (⟨19523,34560,by decide,by decide⟩ : ℚ) (⟨113,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion119.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1139_valid endpointValue1140_valid endpointPass1139_4
theorem atomReplay1139 : Numerics.SpanFeatureBounds (atomOwner ⟨1139,by decide⟩) (atomSpan ⟨1139,by decide⟩) (atomLeft ⟨1139,by decide⟩) (atomRight ⟨1139,by decide⟩) := by
  have hs : atomSpan ⟨1139,by decide⟩ = 112 := by decide +kernel
  have hl : atomLeft ⟨1139,by decide⟩ = (⟨19523,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1139,by decide⟩ = (⟨113,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1139_0_0j0
  · exact n1139_0_0j1
  · exact n1139_0_0j2
  · exact n1139_0_0j3
  · exact n1139_0_0j4
  · exact n1139_0_0j5
  · exact n1139_0_0j6
  · exact n1139_0_0j7
  · exact n1139_0_0j8
  · exact n1139_0_0j9
  · exact n1139_0_0j10
private theorem n1140_0_0j0 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t0
private theorem n1140_0_0j1 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t1
private theorem n1140_0_0j2 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t2
private theorem n1140_0_0j3 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t3
private theorem n1140_0_0j5 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t5
private theorem n1140_0_0j6 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1140_0_0v (fun _ => activeSpan113) n1140_0_0t6
private theorem n1140_0_0j7 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t7
private theorem n1140_0_0j8 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t8
private theorem n1140_0_0j9 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_0_0v (by simp) n1140_0_0t9
private theorem n1140_3_0j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨49987727,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_3_0v (by simp) n1140_3_0t10
private theorem n1140_3_1j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨49987727,88473600,by decide,by decide⟩ : ℚ) (⟨6248519,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_3_1v (by simp) n1140_3_1t10
private theorem n1140_2_0j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨6248519,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_3_0j10 n1140_3_1j10
private theorem n1140_2_1j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨6248519,11059200,by decide,by decide⟩ : ℚ) (⟨781091,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_2_1v (by simp) n1140_2_1t10
private theorem n1140_1_0j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨781091,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_2_0j10 n1140_2_1j10
private theorem n1140_2_2j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨781091,1382400,by decide,by decide⟩ : ℚ) (⟨231447,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_2_2v (by simp) n1140_2_2t10
private theorem n1140_3_6j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨231447,409600,by decide,by decide⟩ : ℚ) (⟨49994297,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_3_6v (by simp) n1140_3_6t10
private theorem n1140_4_14j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨49994297,88473600,by decide,by decide⟩ : ℚ) (⟨14813411,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_4_14v (by simp) n1140_4_14t10
private theorem n1140_5_30j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨14813411,26214400,by decide,by decide⟩ : ℚ) (⟨3199729121,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_5_30v (by simp) n1140_5_30t10
private theorem n1140_6_62j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨3199729121,5662310400,by decide,by decide⟩ : ℚ) (⟨948072787,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_6_62v (by simp) n1140_6_62t10
private theorem n1140_6_63j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨948072787,1677721600,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1140_6_63v (by simp) n1140_6_63t10
private theorem n1140_5_31j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨3199729121,5662310400,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_6_62j10 n1140_6_63j10
private theorem n1140_4_15j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨14813411,26214400,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_5_30j10 n1140_5_31j10
private theorem n1140_3_7j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨49994297,88473600,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_4_14j10 n1140_4_15j10
private theorem n1140_2_3j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨231447,409600,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_3_6j10 n1140_3_7j10
private theorem n1140_1_1j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨781091,1382400,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_2_2j10 n1140_2_3j10
private theorem n1140_0_0j10 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1140_1_0j10 n1140_1_1j10
private theorem n1140_0_0j4 : SpanFeatureComponent (atomOwner ⟨1140,by decide⟩) 113 (⟨113,200,by decide,by decide⟩ : ℚ) (⟨97649,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1140_valid endpointValue1141_valid endpointPass1140_4
theorem atomReplay1140 : Numerics.SpanFeatureBounds (atomOwner ⟨1140,by decide⟩) (atomSpan ⟨1140,by decide⟩) (atomLeft ⟨1140,by decide⟩) (atomRight ⟨1140,by decide⟩) := by
  have hs : atomSpan ⟨1140,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1140,by decide⟩ = (⟨113,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1140,by decide⟩ = (⟨97649,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1140_0_0j0
  · exact n1140_0_0j1
  · exact n1140_0_0j2
  · exact n1140_0_0j3
  · exact n1140_0_0j4
  · exact n1140_0_0j5
  · exact n1140_0_0j6
  · exact n1140_0_0j7
  · exact n1140_0_0j8
  · exact n1140_0_0j9
  · exact n1140_0_0j10
private theorem n1141_0_0j0 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t0
private theorem n1141_0_0j1 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t1
private theorem n1141_0_0j2 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t2
private theorem n1141_0_0j3 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t3
private theorem n1141_0_0j5 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t5
private theorem n1141_0_0j6 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1141_0_0v (fun _ => activeSpan113) n1141_0_0t6
private theorem n1141_0_0j7 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t7
private theorem n1141_0_0j8 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t8
private theorem n1141_0_0j9 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_0_0v (by simp) n1141_0_0t9
private theorem n1141_5_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨25598235583,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_5_0v (by simp) n1141_5_0t10
private theorem n1141_5_1j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨25598235583,45298483200,by decide,by decide⟩ : ℚ) (⟨118510989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_5_1v (by simp) n1141_5_1t10
private theorem n1141_4_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨118510989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_5_0j10 n1141_5_1j10
private theorem n1141_4_1j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨118510989,209715200,by decide,by decide⟩ : ℚ) (⟨399978991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_4_1v (by simp) n1141_4_1t10
private theorem n1141_3_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨399978991,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_4_0j10 n1141_4_1j10
private theorem n1141_3_1j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨399978991,707788800,by decide,by decide⟩ : ℚ) (⟨1851797,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_3_1v (by simp) n1141_3_1t10
private theorem n1141_2_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨1851797,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_3_0j10 n1141_3_1j10
private theorem n1141_2_1j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨1851797,3276800,by decide,by decide⟩ : ℚ) (⟨6250123,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_2_1v (by simp) n1141_2_1t10
private theorem n1141_1_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨6250123,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_2_0j10 n1141_2_1j10
private theorem n1141_2_2j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨6250123,11059200,by decide,by decide⟩ : ℚ) (⟨50003677,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_2_2v (by simp) n1141_2_2t10
private theorem n1141_3_6j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨50003677,88473600,by decide,by decide⟩ : ℚ) (⟨400040857,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_3_6v (by simp) n1141_3_6t10
private theorem n1141_4_14j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨400040857,707788800,by decide,by decide⟩ : ℚ) (⟨3200373937,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_4_14v (by simp) n1141_4_14t10
private theorem n1141_5_30j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨3200373937,5662310400,by decide,by decide⟩ : ℚ) (⟨25603182433,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_5_30v (by simp) n1141_5_30t10
private theorem n1141_5_31j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨25603182433,45298483200,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1141_5_31v (by simp) n1141_5_31t10
private theorem n1141_4_15j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨3200373937,5662310400,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_5_30j10 n1141_5_31j10
private theorem n1141_3_7j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨400040857,707788800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_4_14j10 n1141_4_15j10
private theorem n1141_2_3j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨50003677,88473600,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_3_6j10 n1141_3_7j10
private theorem n1141_1_1j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨6250123,11059200,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_2_2j10 n1141_2_3j10
private theorem n1141_0_0j10 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1141_1_0j10 n1141_1_1j10
private theorem n1141_0_0j4 : SpanFeatureComponent (atomOwner ⟨1141,by decide⟩) 113 (⟨97649,172800,by decide,by decide⟩ : ℚ) (⟨28939,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1141_valid endpointValue1142_valid endpointPass1141_4
theorem atomReplay1141 : Numerics.SpanFeatureBounds (atomOwner ⟨1141,by decide⟩) (atomSpan ⟨1141,by decide⟩) (atomLeft ⟨1141,by decide⟩) (atomRight ⟨1141,by decide⟩) := by
  have hs : atomSpan ⟨1141,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1141,by decide⟩ = (⟨97649,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1141,by decide⟩ = (⟨28939,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1141_0_0j0
  · exact n1141_0_0j1
  · exact n1141_0_0j2
  · exact n1141_0_0j3
  · exact n1141_0_0j4
  · exact n1141_0_0j5
  · exact n1141_0_0j6
  · exact n1141_0_0j7
  · exact n1141_0_0j8
  · exact n1141_0_0j9
  · exact n1141_0_0j10
private theorem n1142_0_0j0 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t0
private theorem n1142_0_0j1 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t1
private theorem n1142_0_0j2 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t2
private theorem n1142_0_0j3 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t3
private theorem n1142_0_0j5 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t5
private theorem n1142_0_0j6 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1142_0_0v (fun _ => activeSpan113) n1142_0_0t6
private theorem n1142_0_0j7 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t7
private theorem n1142_0_0j8 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t8
private theorem n1142_0_0j9 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_0_0v (by simp) n1142_0_0t9
private theorem n1142_5_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨25603569503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_5_0v (by simp) n1142_5_0t10
private theorem n1142_5_1j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨25603569503,45298483200,by decide,by decide⟩ : ℚ) (⟨3200470703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_5_1v (by simp) n1142_5_1t10
private theorem n1142_4_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3200470703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_5_0j10 n1142_5_1j10
private theorem n1142_4_1j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨3200470703,5662310400,by decide,by decide⟩ : ℚ) (⟨400065047,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_4_1v (by simp) n1142_4_1t10
private theorem n1142_3_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨400065047,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_4_0j10 n1142_4_1j10
private theorem n1142_3_1j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨400065047,707788800,by decide,by decide⟩ : ℚ) (⟨50009723,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_3_1v (by simp) n1142_3_1t10
private theorem n1142_2_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨50009723,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_3_0j10 n1142_3_1j10
private theorem n1142_2_1j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨50009723,88473600,by decide,by decide⟩ : ℚ) (⟨6251633,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_2_1v (by simp) n1142_2_1t10
private theorem n1142_1_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨6251633,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_2_0j10 n1142_2_1j10
private theorem n1142_2_2j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨6251633,11059200,by decide,by decide⟩ : ℚ) (⟨1852467,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_2_2v (by simp) n1142_2_2t10
private theorem n1142_3_6j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨1852467,3276800,by decide,by decide⟩ : ℚ) (⟨400147649,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_3_6v (by simp) n1142_3_6t10
private theorem n1142_4_14j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨400147649,707788800,by decide,by decide⟩ : ℚ) (⟨118564499,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_4_14v (by simp) n1142_4_14t10
private theorem n1142_5_30j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨118564499,209715200,by decide,by decide⟩ : ℚ) (⟨25610175233,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_5_30v (by simp) n1142_5_30t10
private theorem n1142_5_31j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨25610175233,45298483200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1142_5_31v (by simp) n1142_5_31t10
private theorem n1142_4_15j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨118564499,209715200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_5_30j10 n1142_5_31j10
private theorem n1142_3_7j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨400147649,707788800,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_4_14j10 n1142_4_15j10
private theorem n1142_2_3j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨1852467,3276800,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_3_6j10 n1142_3_7j10
private theorem n1142_1_1j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨6251633,11059200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_2_2j10 n1142_2_3j10
private theorem n1142_0_0j10 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1142_1_0j10 n1142_1_1j10
private theorem n1142_0_0j4 : SpanFeatureComponent (atomOwner ⟨1142,by decide⟩) 113 (⟨28939,51200,by decide,by decide⟩ : ℚ) (⟨3053,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1142_valid endpointValue1143_valid endpointPass1142_4
theorem atomReplay1142 : Numerics.SpanFeatureBounds (atomOwner ⟨1142,by decide⟩) (atomSpan ⟨1142,by decide⟩) (atomLeft ⟨1142,by decide⟩) (atomRight ⟨1142,by decide⟩) := by
  have hs : atomSpan ⟨1142,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1142,by decide⟩ = (⟨28939,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1142,by decide⟩ = (⟨3053,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1142_0_0j0
  · exact n1142_0_0j1
  · exact n1142_0_0j2
  · exact n1142_0_0j3
  · exact n1142_0_0j4
  · exact n1142_0_0j5
  · exact n1142_0_0j6
  · exact n1142_0_0j7
  · exact n1142_0_0j8
  · exact n1142_0_0j9
  · exact n1142_0_0j10
private theorem n1143_0_0j0 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t0
private theorem n1143_0_0j1 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t1
private theorem n1143_0_0j2 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t2
private theorem n1143_0_0j3 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t3
private theorem n1143_0_0j5 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t5
private theorem n1143_0_0j6 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1143_0_0v (fun _ => activeSpan113) n1143_0_0t6
private theorem n1143_0_0j7 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t7
private theorem n1143_0_0j8 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t8
private theorem n1143_0_0j9 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_0_0v (by simp) n1143_0_0t9
private theorem n1143_5_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨948543213,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_5_0v (by simp) n1143_5_0t10
private theorem n1143_5_1j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨948543213,1677721600,by decide,by decide⟩ : ℚ) (⟨3201364351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_5_1v (by simp) n1143_5_1t10
private theorem n1143_4_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨3201364351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_5_0j10 n1143_5_1j10
private theorem n1143_4_1j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3201364351,5662310400,by decide,by decide⟩ : ℚ) (⟨14821421,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_4_1v (by simp) n1143_4_1t10
private theorem n1143_3_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨14821421,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_4_0j10 n1143_4_1j10
private theorem n1143_3_1j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨14821421,26214400,by decide,by decide⟩ : ℚ) (⟨50024287,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_3_1v (by simp) n1143_3_1t10
private theorem n1143_2_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨50024287,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_3_0j10 n1143_3_1j10
private theorem n1143_2_1j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨50024287,88473600,by decide,by decide⟩ : ℚ) (⟨231613,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_2_1v (by simp) n1143_2_1t10
private theorem n1143_1_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨231613,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_2_0j10 n1143_2_1j10
private theorem n1143_2_2j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨231613,409600,by decide,by decide⟩ : ℚ) (⟨50032709,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_2_2v (by simp) n1143_2_2t10
private theorem n1143_3_6j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨50032709,88473600,by decide,by decide⟩ : ℚ) (⟨14825163,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_3_6v (by simp) n1143_3_6t10
private theorem n1143_4_14j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨14825163,26214400,by decide,by decide⟩ : ℚ) (⟨3202307153,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_4_14v (by simp) n1143_4_14t10
private theorem n1143_5_30j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3202307153,5662310400,by decide,by decide⟩ : ℚ) (⟨948842483,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_5_30v (by simp) n1143_5_30t10
private theorem n1143_5_31j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨948842483,1677721600,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1143_5_31v (by simp) n1143_5_31t10
private theorem n1143_4_15j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3202307153,5662310400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_5_30j10 n1143_5_31j10
private theorem n1143_3_7j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨14825163,26214400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_4_14j10 n1143_4_15j10
private theorem n1143_2_3j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨50032709,88473600,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_3_6j10 n1143_3_7j10
private theorem n1143_1_1j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨231613,409600,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_2_2j10 n1143_2_3j10
private theorem n1143_0_0j10 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1143_1_0j10 n1143_1_1j10
private theorem n1143_0_0j4 : SpanFeatureComponent (atomOwner ⟨1143,by decide⟩) 113 (⟨3053,5400,by decide,by decide⟩ : ℚ) (⟨781831,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1143_valid endpointValue1144_valid endpointPass1143_4
theorem atomReplay1143 : Numerics.SpanFeatureBounds (atomOwner ⟨1143,by decide⟩) (atomSpan ⟨1143,by decide⟩) (atomLeft ⟨1143,by decide⟩) (atomRight ⟨1143,by decide⟩) := by
  have hs : atomSpan ⟨1143,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1143,by decide⟩ = (⟨3053,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1143,by decide⟩ = (⟨781831,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1143_0_0j0
  · exact n1143_0_0j1
  · exact n1143_0_0j2
  · exact n1143_0_0j3
  · exact n1143_0_0j4
  · exact n1143_0_0j5
  · exact n1143_0_0j6
  · exact n1143_0_0j7
  · exact n1143_0_0j8
  · exact n1143_0_0j9
  · exact n1143_0_0j10
private theorem n1144_0_0j0 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t0
private theorem n1144_0_0j1 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t1
private theorem n1144_0_0j2 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t2
private theorem n1144_0_0j3 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t3
private theorem n1144_0_0j5 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t5
private theorem n1144_0_0j6 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1144_0_0v (fun _ => activeSpan113) n1144_0_0t6
private theorem n1144_0_0j7 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t7
private theorem n1144_0_0j8 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t8
private theorem n1144_0_0j9 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_0_0v (by simp) n1144_0_0t9
private theorem n1144_5_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨25619330719,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_5_0v (by simp) n1144_5_0t10
private theorem n1144_5_1j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨25619330719,45298483200,by decide,by decide⟩ : ℚ) (⟨118609373,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_5_1v (by simp) n1144_5_1t10
private theorem n1144_4_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨118609373,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_5_0j10 n1144_5_1j10
private theorem n1144_4_1j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨118609373,209715200,by decide,by decide⟩ : ℚ) (⟨400315879,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_4_1v (by simp) n1144_4_1t10
private theorem n1144_3_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨400315879,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_4_0j10 n1144_4_1j10
private theorem n1144_3_1j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨400315879,707788800,by decide,by decide⟩ : ℚ) (⟨1853401,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_3_1v (by simp) n1144_3_1t10
private theorem n1144_2_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨1853401,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_3_0j10 n1144_3_1j10
private theorem n1144_2_1j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨1853401,3276800,by decide,by decide⟩ : ℚ) (⟨6255829,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_2_1v (by simp) n1144_2_1t10
private theorem n1144_1_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨6255829,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_2_0j10 n1144_2_1j10
private theorem n1144_2_2j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨6255829,11059200,by decide,by decide⟩ : ℚ) (⟨50051593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_2_2v (by simp) n1144_2_2t10
private theorem n1144_3_6j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨50051593,88473600,by decide,by decide⟩ : ℚ) (⟨400433041,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_3_6v (by simp) n1144_3_6t10
private theorem n1144_4_14j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨400433041,707788800,by decide,by decide⟩ : ℚ) (⟨3203546401,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_4_14v (by simp) n1144_4_14t10
private theorem n1144_5_30j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨3203546401,5662310400,by decide,by decide⟩ : ℚ) (⟨25628701249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_5_30v (by simp) n1144_5_30t10
private theorem n1144_5_31j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨25628701249,45298483200,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1144_5_31v (by simp) n1144_5_31t10
private theorem n1144_4_15j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨3203546401,5662310400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_5_30j10 n1144_5_31j10
private theorem n1144_3_7j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨400433041,707788800,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_4_14j10 n1144_4_15j10
private theorem n1144_2_3j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨50051593,88473600,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_3_6j10 n1144_3_7j10
private theorem n1144_1_1j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨6255829,11059200,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_2_2j10 n1144_2_3j10
private theorem n1144_0_0j10 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1144_1_0j10 n1144_1_1j10
private theorem n1144_0_0j4 : SpanFeatureComponent (atomOwner ⟨1144,by decide⟩) 113 (⟨781831,1382400,by decide,by decide⟩ : ℚ) (⟨3621,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1144_valid endpointValue1145_valid endpointPass1144_4
theorem atomReplay1144 : Numerics.SpanFeatureBounds (atomOwner ⟨1144,by decide⟩) (atomSpan ⟨1144,by decide⟩) (atomLeft ⟨1144,by decide⟩) (atomRight ⟨1144,by decide⟩) := by
  have hs : atomSpan ⟨1144,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1144,by decide⟩ = (⟨781831,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1144,by decide⟩ = (⟨3621,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1144_0_0j0
  · exact n1144_0_0j1
  · exact n1144_0_0j2
  · exact n1144_0_0j3
  · exact n1144_0_0j4
  · exact n1144_0_0j5
  · exact n1144_0_0j6
  · exact n1144_0_0j7
  · exact n1144_0_0j8
  · exact n1144_0_0j9
  · exact n1144_0_0j10
private theorem n1145_0_0j0 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t0
private theorem n1145_0_0j1 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t1
private theorem n1145_0_0j2 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t2
private theorem n1145_0_0j3 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t3
private theorem n1145_0_0j5 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t5
private theorem n1145_0_0j6 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1145_0_0v (fun _ => activeSpan113) n1145_0_0t6
private theorem n1145_0_0j7 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t7
private theorem n1145_0_0j8 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t8
private theorem n1145_0_0j9 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_0_0v (by simp) n1145_0_0t9
private theorem n1145_4_0j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨25629364799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_4_0v (by simp) n1145_4_0t10
private theorem n1145_4_1j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨25629364799,45298483200,by decide,by decide⟩ : ℚ) (⟨3203712287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_4_1v (by simp) n1145_4_1t10
private theorem n1145_3_0j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨3203712287,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_4_0j10 n1145_4_1j10
private theorem n1145_3_1j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3203712287,5662310400,by decide,by decide⟩ : ℚ) (⟨400474511,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_3_1v (by simp) n1145_3_1t10
private theorem n1145_2_0j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨400474511,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_3_0j10 n1145_3_1j10
private theorem n1145_2_1j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨400474511,707788800,by decide,by decide⟩ : ℚ) (⟨50061959,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_2_1v (by simp) n1145_2_1t10
private theorem n1145_1_0j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨50061959,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_2_0j10 n1145_2_1j10
private theorem n1145_2_2j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨50061959,88473600,by decide,by decide⟩ : ℚ) (⟨14833967,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_2_2v (by simp) n1145_2_2t10
private theorem n1145_3_6j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨14833967,26214400,by decide,by decide⟩ : ℚ) (⟨3204223433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_3_6v (by simp) n1145_3_6t10
private theorem n1145_4_14j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3204223433,5662310400,by decide,by decide⟩ : ℚ) (⟨949412419,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_4_14v (by simp) n1145_4_14t10
private theorem n1145_4_15j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨949412419,1677721600,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1145_4_15v (by simp) n1145_4_15t10
private theorem n1145_3_7j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3204223433,5662310400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_4_14j10 n1145_4_15j10
private theorem n1145_2_3j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨14833967,26214400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_3_6j10 n1145_3_7j10
private theorem n1145_1_1j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨50061959,88473600,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_2_2j10 n1145_2_3j10
private theorem n1145_0_0j10 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1145_1_0j10 n1145_1_1j10
private theorem n1145_0_0j4 : SpanFeatureComponent (atomOwner ⟨1145,by decide⟩) 113 (⟨3621,6400,by decide,by decide⟩ : ℚ) (⟨6258419,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1145_valid endpointValue1146_valid endpointPass1145_4
theorem atomReplay1145 : Numerics.SpanFeatureBounds (atomOwner ⟨1145,by decide⟩) (atomSpan ⟨1145,by decide⟩) (atomLeft ⟨1145,by decide⟩) (atomRight ⟨1145,by decide⟩) := by
  have hs : atomSpan ⟨1145,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1145,by decide⟩ = (⟨3621,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1145,by decide⟩ = (⟨6258419,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1145_0_0j0
  · exact n1145_0_0j1
  · exact n1145_0_0j2
  · exact n1145_0_0j3
  · exact n1145_0_0j4
  · exact n1145_0_0j5
  · exact n1145_0_0j6
  · exact n1145_0_0j7
  · exact n1145_0_0j8
  · exact n1145_0_0j9
  · exact n1145_0_0j10
private theorem n1146_0_0j0 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t0
private theorem n1146_0_0j1 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t1
private theorem n1146_0_0j2 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t2
private theorem n1146_0_0j3 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t3
private theorem n1146_0_0j5 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t5
private theorem n1146_0_0j6 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1146_0_0v (fun _ => activeSpan113) n1146_0_0t6
private theorem n1146_0_0j7 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t7
private theorem n1146_0_0j8 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t8
private theorem n1146_0_0j9 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_0_0v (by simp) n1146_0_0t9
private theorem n1146_4_0j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨25634834191,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_4_0v (by simp) n1146_4_0t10
private theorem n1146_4_1j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨25634834191,45298483200,by decide,by decide⟩ : ℚ) (⟨118681413,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_4_1v (by simp) n1146_4_1t10
private theorem n1146_3_0j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨118681413,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_4_0j10 n1146_4_1j10
private theorem n1146_3_1j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨118681413,209715200,by decide,by decide⟩ : ℚ) (⟨400560787,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_3_1v (by simp) n1146_3_1t10
private theorem n1146_2_0j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨400560787,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_3_0j10 n1146_3_1j10
private theorem n1146_2_1j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨400560787,707788800,by decide,by decide⟩ : ℚ) (⟨1854551,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_2_1v (by simp) n1146_2_1t10
private theorem n1146_1_0j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨1854551,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_2_0j10 n1146_2_1j10
private theorem n1146_2_2j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨1854551,3276800,by decide,by decide⟩ : ℚ) (⟨400605497,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_2_2v (by simp) n1146_2_2t10
private theorem n1146_3_6j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨400605497,707788800,by decide,by decide⟩ : ℚ) (⟨118701283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_3_6v (by simp) n1146_3_6t10
private theorem n1146_4_14j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨118701283,209715200,by decide,by decide⟩ : ℚ) (⟨25639841249,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_4_14v (by simp) n1146_4_14t10
private theorem n1146_4_15j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨25639841249,45298483200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1146_4_15v (by simp) n1146_4_15t10
private theorem n1146_3_7j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨118701283,209715200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_4_14j10 n1146_4_15j10
private theorem n1146_2_3j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨400605497,707788800,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_3_6j10 n1146_3_7j10
private theorem n1146_1_1j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨1854551,3276800,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_2_2j10 n1146_2_3j10
private theorem n1146_0_0j10 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1146_1_0j10 n1146_1_1j10
private theorem n1146_0_0j4 : SpanFeatureComponent (atomOwner ⟨1146,by decide⟩) 113 (⟨6258419,11059200,by decide,by decide⟩ : ℚ) (⟨782477,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1146_valid endpointValue1147_valid endpointPass1146_4
theorem atomReplay1146 : Numerics.SpanFeatureBounds (atomOwner ⟨1146,by decide⟩) (atomSpan ⟨1146,by decide⟩) (atomLeft ⟨1146,by decide⟩) (atomRight ⟨1146,by decide⟩) := by
  have hs : atomSpan ⟨1146,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1146,by decide⟩ = (⟨6258419,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1146,by decide⟩ = (⟨782477,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1146_0_0j0
  · exact n1146_0_0j1
  · exact n1146_0_0j2
  · exact n1146_0_0j3
  · exact n1146_0_0j4
  · exact n1146_0_0j5
  · exact n1146_0_0j6
  · exact n1146_0_0j7
  · exact n1146_0_0j8
  · exact n1146_0_0j9
  · exact n1146_0_0j10
private theorem n1147_0_0j0 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t0
private theorem n1147_0_0j1 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t1
private theorem n1147_0_0j2 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t2
private theorem n1147_0_0j3 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t3
private theorem n1147_0_0j5 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t5
private theorem n1147_0_0j6 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1147_0_0v (fun _ => activeSpan113) n1147_0_0t6
private theorem n1147_0_0j7 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t7
private theorem n1147_0_0j8 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t8
private theorem n1147_0_0j9 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_0_0v (by simp) n1147_0_0t9
private theorem n1147_4_0j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨949650829,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_4_0v (by simp) n1147_4_0t10
private theorem n1147_4_1j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨949650829,1677721600,by decide,by decide⟩ : ℚ) (⟨3205117423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_4_1v (by simp) n1147_4_1t10
private theorem n1147_3_0j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨3205117423,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_4_0j10 n1147_4_1j10
private theorem n1147_3_1j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨3205117423,5662310400,by decide,by decide⟩ : ℚ) (⟨14838933,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_3_1v (by simp) n1147_3_1t10
private theorem n1147_2_0j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨14838933,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_3_0j10 n1147_3_1j10
private theorem n1147_2_1j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨14838933,26214400,by decide,by decide⟩ : ℚ) (⟨50084299,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_2_1v (by simp) n1147_2_1t10
private theorem n1147_1_0j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨50084299,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_2_0j10 n1147_2_1j10
private theorem n1147_2_2j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨50084299,88473600,by decide,by decide⟩ : ℚ) (⟨400697821,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_2_2v (by simp) n1147_2_2t10
private theorem n1147_3_6j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨400697821,707788800,by decide,by decide⟩ : ℚ) (⟨3205676953,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_3_6v (by simp) n1147_3_6t10
private theorem n1147_4_14j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨3205676953,5662310400,by decide,by decide⟩ : ℚ) (⟨25645794481,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_4_14v (by simp) n1147_4_14t10
private theorem n1147_4_15j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨25645794481,45298483200,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1147_4_15v (by simp) n1147_4_15t10
private theorem n1147_3_7j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨3205676953,5662310400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_4_14j10 n1147_4_15j10
private theorem n1147_2_3j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨400697821,707788800,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_3_6j10 n1147_3_7j10
private theorem n1147_1_1j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨50084299,88473600,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_2_2j10 n1147_2_3j10
private theorem n1147_0_0j10 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1147_1_0j10 n1147_1_1j10
private theorem n1147_0_0j4 : SpanFeatureComponent (atomOwner ⟨1147,by decide⟩) 113 (⟨782477,1382400,by decide,by decide⟩ : ℚ) (⟨231899,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1147_valid endpointValue1148_valid endpointPass1147_4
theorem atomReplay1147 : Numerics.SpanFeatureBounds (atomOwner ⟨1147,by decide⟩) (atomSpan ⟨1147,by decide⟩) (atomLeft ⟨1147,by decide⟩) (atomRight ⟨1147,by decide⟩) := by
  have hs : atomSpan ⟨1147,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1147,by decide⟩ = (⟨782477,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1147,by decide⟩ = (⟨231899,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1147_0_0j0
  · exact n1147_0_0j1
  · exact n1147_0_0j2
  · exact n1147_0_0j3
  · exact n1147_0_0j4
  · exact n1147_0_0j5
  · exact n1147_0_0j6
  · exact n1147_0_0j7
  · exact n1147_0_0j8
  · exact n1147_0_0j9
  · exact n1147_0_0j10
private theorem n1148_0_0j0 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t0
private theorem n1148_0_0j1 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t1
private theorem n1148_0_0j2 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t2
private theorem n1148_0_0j3 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t3
private theorem n1148_0_0j5 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t5
private theorem n1148_0_0j6 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1148_0_0v (fun _ => activeSpan113) n1148_0_0t6
private theorem n1148_0_0j7 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t7
private theorem n1148_0_0j8 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t8
private theorem n1148_0_0j9 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_0_0v (by simp) n1148_0_0t9
private theorem n1148_4_0j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨25646554799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_4_0v (by simp) n1148_4_0t10
private theorem n1148_4_1j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨25646554799,45298483200,by decide,by decide⟩ : ℚ) (⟨3205867031,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_4_1v (by simp) n1148_4_1t10
private theorem n1148_3_0j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨3205867031,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_4_0j10 n1148_4_1j10
private theorem n1148_3_1j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨3205867031,5662310400,by decide,by decide⟩ : ℚ) (⟨400745339,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_3_1v (by simp) n1148_3_1t10
private theorem n1148_2_0j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨400745339,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_3_0j10 n1148_3_1j10
private theorem n1148_2_1j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨400745339,707788800,by decide,by decide⟩ : ℚ) (⟨50096177,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_2_1v (by simp) n1148_2_1t10
private theorem n1148_1_0j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨50096177,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_2_0j10 n1148_2_1j10
private theorem n1148_2_2j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨50096177,88473600,by decide,by decide⟩ : ℚ) (⟨14844211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_2_2v (by simp) n1148_2_2t10
private theorem n1148_3_6j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨14844211,26214400,by decide,by decide⟩ : ℚ) (⟨3206447297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_3_6v (by simp) n1148_3_6t10
private theorem n1148_4_14j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨3206447297,5662310400,by decide,by decide⟩ : ℚ) (⟨950072979,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_4_14v (by simp) n1148_4_14t10
private theorem n1148_4_15j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨950072979,1677721600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1148_4_15v (by simp) n1148_4_15t10
private theorem n1148_3_7j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨3206447297,5662310400,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_4_14j10 n1148_4_15j10
private theorem n1148_2_3j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨14844211,26214400,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_3_6j10 n1148_3_7j10
private theorem n1148_1_1j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨50096177,88473600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_2_2j10 n1148_2_3j10
private theorem n1148_0_0j10 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1148_1_0j10 n1148_1_1j10
private theorem n1148_0_0j4 : SpanFeatureComponent (atomOwner ⟨1148,by decide⟩) 113 (⟨231899,409600,by decide,by decide⟩ : ℚ) (⟨1529,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1148_valid endpointValue1149_valid endpointPass1148_4
theorem atomReplay1148 : Numerics.SpanFeatureBounds (atomOwner ⟨1148,by decide⟩) (atomSpan ⟨1148,by decide⟩) (atomLeft ⟨1148,by decide⟩) (atomRight ⟨1148,by decide⟩) := by
  have hs : atomSpan ⟨1148,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1148,by decide⟩ = (⟨231899,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1148,by decide⟩ = (⟨1529,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1148_0_0j0
  · exact n1148_0_0j1
  · exact n1148_0_0j2
  · exact n1148_0_0j3
  · exact n1148_0_0j4
  · exact n1148_0_0j5
  · exact n1148_0_0j6
  · exact n1148_0_0j7
  · exact n1148_0_0j8
  · exact n1148_0_0j9
  · exact n1148_0_0j10
private theorem n1149_0_0j0 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t0
private theorem n1149_0_0j1 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t1
private theorem n1149_0_0j2 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t2
private theorem n1149_0_0j3 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t3
private theorem n1149_0_0j5 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t5
private theorem n1149_0_0j6 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1149_0_0v (fun _ => activeSpan113) n1149_0_0t6
private theorem n1149_0_0j7 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t7
private theorem n1149_0_0j8 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t8
private theorem n1149_0_0j9 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_0_0v (by simp) n1149_0_0t9
private theorem n1149_4_0j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨25652756863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_4_0v (by simp) n1149_4_0t10
private theorem n1149_4_1j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨25652756863,45298483200,by decide,by decide⟩ : ℚ) (⟨118764589,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_4_1v (by simp) n1149_4_1t10
private theorem n1149_3_0j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨118764589,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_4_0j10 n1149_4_1j10
private theorem n1149_3_1j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨118764589,209715200,by decide,by decide⟩ : ℚ) (⟨400842847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_3_1v (by simp) n1149_3_1t10
private theorem n1149_2_0j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨400842847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_3_0j10 n1149_3_1j10
private theorem n1149_2_1j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨400842847,707788800,by decide,by decide⟩ : ℚ) (⟨1855869,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_2_1v (by simp) n1149_2_1t10
private theorem n1149_1_0j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨1855869,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_2_0j10 n1149_2_1j10
private theorem n1149_2_2j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1855869,3276800,by decide,by decide⟩ : ℚ) (⟨400892741,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_2_2v (by simp) n1149_2_2t10
private theorem n1149_3_6j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨400892741,707788800,by decide,by decide⟩ : ℚ) (⟨118786763,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_3_6v (by simp) n1149_3_6t10
private theorem n1149_4_14j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨118786763,209715200,by decide,by decide⟩ : ℚ) (⟨25658344529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_4_14v (by simp) n1149_4_14t10
private theorem n1149_4_15j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨25658344529,45298483200,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1149_4_15v (by simp) n1149_4_15t10
private theorem n1149_3_7j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨118786763,209715200,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_4_14j10 n1149_4_15j10
private theorem n1149_2_3j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨400892741,707788800,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_3_6j10 n1149_3_7j10
private theorem n1149_1_1j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1855869,3276800,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_2_2j10 n1149_2_3j10
private theorem n1149_0_0j10 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1149_1_0j10 n1149_1_1j10
private theorem n1149_0_0j4 : SpanFeatureComponent (atomOwner ⟨1149,by decide⟩) 113 (⟨1529,2700,by decide,by decide⟩ : ℚ) (⟨6264343,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1149_valid endpointValue1150_valid endpointPass1149_4
theorem atomReplay1149 : Numerics.SpanFeatureBounds (atomOwner ⟨1149,by decide⟩) (atomSpan ⟨1149,by decide⟩) (atomLeft ⟨1149,by decide⟩) (atomRight ⟨1149,by decide⟩) := by
  have hs : atomSpan ⟨1149,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1149,by decide⟩ = (⟨1529,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1149,by decide⟩ = (⟨6264343,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1149_0_0j0
  · exact n1149_0_0j1
  · exact n1149_0_0j2
  · exact n1149_0_0j3
  · exact n1149_0_0j4
  · exact n1149_0_0j5
  · exact n1149_0_0j6
  · exact n1149_0_0j7
  · exact n1149_0_0j8
  · exact n1149_0_0j9
  · exact n1149_0_0j10
private theorem n1150_0_0j0 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t0
private theorem n1150_0_0j1 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t1
private theorem n1150_0_0j2 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t2
private theorem n1150_0_0j3 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t3
private theorem n1150_0_0j5 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t5
private theorem n1150_0_0j6 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1150_0_0v (fun _ => activeSpan113) n1150_0_0t6
private theorem n1150_0_0j7 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t7
private theorem n1150_0_0j8 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t8
private theorem n1150_0_0j9 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_0_0v (by simp) n1150_0_0t9
private theorem n1150_4_0j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨950339037,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_4_0v (by simp) n1150_4_0t10
private theorem n1150_4_1j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨950339037,1677721600,by decide,by decide⟩ : ℚ) (⟨3207444967,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_4_1v (by simp) n1150_4_1t10
private theorem n1150_3_0j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨3207444967,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_4_0j10 n1150_4_1j10
private theorem n1150_3_1j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨3207444967,5662310400,by decide,by decide⟩ : ℚ) (⟨14849753,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_3_1v (by simp) n1150_3_1t10
private theorem n1150_2_0j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨14849753,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_3_0j10 n1150_3_1j10
private theorem n1150_2_1j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨14849753,26214400,by decide,by decide⟩ : ℚ) (⟨50121109,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_2_1v (by simp) n1150_2_1t10
private theorem n1150_1_0j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨50121109,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_2_0j10 n1150_2_1j10
private theorem n1150_2_2j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨50121109,88473600,by decide,by decide⟩ : ℚ) (⟨400994569,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_2_2v (by simp) n1150_2_2t10
private theorem n1150_3_6j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨400994569,707788800,by decide,by decide⟩ : ℚ) (⟨3208059793,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_3_6v (by simp) n1150_3_6t10
private theorem n1150_4_14j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨3208059793,5662310400,by decide,by decide⟩ : ℚ) (⟨25664892193,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_4_14v (by simp) n1150_4_14t10
private theorem n1150_4_15j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨25664892193,45298483200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1150_4_15v (by simp) n1150_4_15t10
private theorem n1150_3_7j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨3208059793,5662310400,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_4_14j10 n1150_4_15j10
private theorem n1150_2_3j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨400994569,707788800,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_3_6j10 n1150_3_7j10
private theorem n1150_1_1j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨50121109,88473600,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_2_2j10 n1150_2_3j10
private theorem n1150_0_0j10 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1150_1_0j10 n1150_1_1j10
private theorem n1150_0_0j4 : SpanFeatureComponent (atomOwner ⟨1150,by decide⟩) 113 (⟨6264343,11059200,by decide,by decide⟩ : ℚ) (⟨29009,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1150_valid endpointValue1151_valid endpointPass1150_4
theorem atomReplay1150 : Numerics.SpanFeatureBounds (atomOwner ⟨1150,by decide⟩) (atomSpan ⟨1150,by decide⟩) (atomLeft ⟨1150,by decide⟩) (atomRight ⟨1150,by decide⟩) := by
  have hs : atomSpan ⟨1150,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1150,by decide⟩ = (⟨6264343,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1150,by decide⟩ = (⟨29009,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1150_0_0j0
  · exact n1150_0_0j1
  · exact n1150_0_0j2
  · exact n1150_0_0j3
  · exact n1150_0_0j4
  · exact n1150_0_0j5
  · exact n1150_0_0j6
  · exact n1150_0_0j7
  · exact n1150_0_0j8
  · exact n1150_0_0j9
  · exact n1150_0_0j10
private theorem n1151_0_0j0 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t0
private theorem n1151_0_0j1 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t1
private theorem n1151_0_0j2 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t2
private theorem n1151_0_0j3 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t3
private theorem n1151_0_0j5 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t5
private theorem n1151_0_0j6 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes113) n1151_0_0v (fun _ => activeSpan113) n1151_0_0t6
private theorem n1151_0_0j7 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t7
private theorem n1151_0_0j8 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t8
private theorem n1151_0_0j9 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_0_0v (by simp) n1151_0_0t9
private theorem n1151_4_0j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨25665721631,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_4_0v (by simp) n1151_4_0t10
private theorem n1151_4_1j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨25665721631,45298483200,by decide,by decide⟩ : ℚ) (⟨3208267151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_4_1v (by simp) n1151_4_1t10
private theorem n1151_3_0j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨3208267151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_4_0j10 n1151_4_1j10
private theorem n1151_3_1j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨3208267151,5662310400,by decide,by decide⟩ : ℚ) (⟨401046407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_3_1v (by simp) n1151_3_1t10
private theorem n1151_2_0j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨401046407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_3_0j10 n1151_3_1j10
private theorem n1151_2_1j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨401046407,707788800,by decide,by decide⟩ : ℚ) (⟨50134067,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_2_1v (by simp) n1151_2_1t10
private theorem n1151_1_0j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨50134067,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_2_0j10 n1151_2_1j10
private theorem n1151_2_2j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨50134067,88473600,by decide,by decide⟩ : ℚ) (⟨14855511,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_2_2v (by simp) n1151_2_2t10
private theorem n1151_3_6j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨14855511,26214400,by decide,by decide⟩ : ℚ) (⟨3208895801,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_3_6v (by simp) n1151_3_6t10
private theorem n1151_4_14j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨3208895801,5662310400,by decide,by decide⟩ : ℚ) (⟨950799587,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_4_14v (by simp) n1151_4_14t10
private theorem n1151_4_15j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨950799587,1677721600,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1151_4_15v (by simp) n1151_4_15t10
private theorem n1151_3_7j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨3208895801,5662310400,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_4_14j10 n1151_4_15j10
private theorem n1151_2_3j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨14855511,26214400,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_3_6j10 n1151_3_7j10
private theorem n1151_1_1j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨50134067,88473600,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_2_2j10 n1151_2_3j10
private theorem n1151_0_0j10 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1151_1_0j10 n1151_1_1j10
private theorem n1151_0_0j4 : SpanFeatureComponent (atomOwner ⟨1151,by decide⟩) 113 (⟨29009,51200,by decide,by decide⟩ : ℚ) (⟨6267581,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion120.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1151_valid endpointValue1152_valid endpointPass1151_4
theorem atomReplay1151 : Numerics.SpanFeatureBounds (atomOwner ⟨1151,by decide⟩) (atomSpan ⟨1151,by decide⟩) (atomLeft ⟨1151,by decide⟩) (atomRight ⟨1151,by decide⟩) := by
  have hs : atomSpan ⟨1151,by decide⟩ = 113 := by decide +kernel
  have hl : atomLeft ⟨1151,by decide⟩ = (⟨29009,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1151,by decide⟩ = (⟨6267581,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1151_0_0j0
  · exact n1151_0_0j1
  · exact n1151_0_0j2
  · exact n1151_0_0j3
  · exact n1151_0_0j4
  · exact n1151_0_0j5
  · exact n1151_0_0j6
  · exact n1151_0_0j7
  · exact n1151_0_0j8
  · exact n1151_0_0j9
  · exact n1151_0_0j10

theorem replayPart35 : CoversIndices AtomReplayed 1120 1152 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1120 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1120
  · intro h
    exact atomReplay1121
  · intro h
    exact atomReplay1122
  · intro h
    exact atomReplay1123
  · intro h
    exact atomReplay1124
  · intro h
    exact atomReplay1125
  · intro h
    exact atomReplay1126
  · intro h
    exact atomReplay1127
  · intro h
    exact atomReplay1128
  · intro h
    exact atomReplay1129
  · intro h
    exact atomReplay1130
  · intro h
    exact atomReplay1131
  · intro h
    exact atomReplay1132
  · intro h
    exact atomReplay1133
  · intro h
    exact atomReplay1134
  · intro h
    exact atomReplay1135
  · intro h
    exact atomReplay1136
  · intro h
    exact atomReplay1137
  · intro h
    exact atomReplay1138
  · intro h
    exact atomReplay1139
  · intro h
    exact atomReplay1140
  · intro h
    exact atomReplay1141
  · intro h
    exact atomReplay1142
  · intro h
    exact atomReplay1143
  · intro h
    exact atomReplay1144
  · intro h
    exact atomReplay1145
  · intro h
    exact atomReplay1146
  · intro h
    exact atomReplay1147
  · intro h
    exact atomReplay1148
  · intro h
    exact atomReplay1149
  · intro h
    exact atomReplay1150
  · intro h
    exact atomReplay1151
end Frankl.CertificateFeature
