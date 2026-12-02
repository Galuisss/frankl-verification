import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part034
import Frankl.CertificateFeatureReplay.Part032
import Frankl.CertificateActiveSets.Part025
import Frankl.CertificateActiveSets.Part026
import Frankl.CertificateActiveSets.Part027
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part013
import Frankl.CertificateDerivativeRegions.Part014
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1088_0_0j0 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t0
private theorem n1088_0_0j1 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t1
private theorem n1088_0_0j2 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t2
private theorem n1088_0_0j3 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t3
private theorem n1088_0_0j5 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t5
private theorem n1088_0_0j6 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes101) n1088_0_0v (fun _ => activeSpan101) n1088_0_0t6
private theorem n1088_0_0j7 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t7
private theorem n1088_0_0j8 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t8
private theorem n1088_0_0j9 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_0_0v (by simp) n1088_0_0t9
private theorem n1088_1_0j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨2729,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_1_0v (by simp) n1088_1_0t10
private theorem n1088_2_2j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨2729,5400,by decide,by decide⟩ : ℚ) (⟨3237,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_2_2v (by simp) n1088_2_2t10
private theorem n1088_3_6j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨3237,6400,by decide,by decide⟩ : ℚ) (⟨699533,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_3_6v (by simp) n1088_3_6t10
private theorem n1088_4_14j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨699533,1382400,by decide,by decide⟩ : ℚ) (⟨207323,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_4_14v (by simp) n1088_4_14t10
private theorem n1088_5_30j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨207323,409600,by decide,by decide⟩ : ℚ) (⟨44787761,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_5_30v (by simp) n1088_5_30t10
private theorem n1088_6_62j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨44787761,88473600,by decide,by decide⟩ : ℚ) (⟨13271347,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_6_62v (by simp) n1088_6_62t10
private theorem n1088_7_126j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨13271347,26214400,by decide,by decide⟩ : ℚ) (⟨2866708673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_7_126v (by simp) n1088_7_126t10
private theorem n1088_8_254j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨2866708673,5662310400,by decide,by decide⟩ : ℚ) (⟨849409683,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_8_254v (by simp) n1088_8_254t10
private theorem n1088_8_255j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨849409683,1677721600,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1088_8_255v (by simp) n1088_8_255t10
private theorem n1088_7_127j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨2866708673,5662310400,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_8_254j10 n1088_8_255j10
private theorem n1088_6_63j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨13271347,26214400,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_7_126j10 n1088_7_127j10
private theorem n1088_5_31j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨44787761,88473600,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_6_62j10 n1088_6_63j10
private theorem n1088_4_15j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨207323,409600,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_5_30j10 n1088_5_31j10
private theorem n1088_3_7j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨699533,1382400,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_4_14j10 n1088_4_15j10
private theorem n1088_2_3j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨3237,6400,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_3_6j10 n1088_3_7j10
private theorem n1088_1_1j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨2729,5400,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_2_2j10 n1088_2_3j10
private theorem n1088_0_0j10 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1088_1_0j10 n1088_1_1j10
private theorem n1088_0_0j4 : SpanFeatureComponent (atomOwner ⟨1088,by decide⟩) 101 (⟨101,200,by decide,by decide⟩ : ℚ) (⟨1367,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion108.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1088_valid endpointValue1089_valid endpointPass1088_4
theorem atomReplay1088 : Numerics.SpanFeatureBounds (atomOwner ⟨1088,by decide⟩) (atomSpan ⟨1088,by decide⟩) (atomLeft ⟨1088,by decide⟩) (atomRight ⟨1088,by decide⟩) := by
  have hs : atomSpan ⟨1088,by decide⟩ = 101 := by decide +kernel
  have hl : atomLeft ⟨1088,by decide⟩ = (⟨101,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1088,by decide⟩ = (⟨1367,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1088_0_0j0
  · exact n1088_0_0j1
  · exact n1088_0_0j2
  · exact n1088_0_0j3
  · exact n1088_0_0j4
  · exact n1088_0_0j5
  · exact n1088_0_0j6
  · exact n1088_0_0j7
  · exact n1088_0_0j8
  · exact n1088_0_0j9
  · exact n1088_0_0j10
private theorem n1089_0_0j0 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t0
private theorem n1089_0_0j1 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t1
private theorem n1089_0_0j2 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t2
private theorem n1089_0_0j3 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t3
private theorem n1089_0_0j6 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes101) n1089_0_0v (fun _ => activeSpan101) n1089_0_0t6
private theorem n1089_0_0j7 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t7
private theorem n1089_0_0j8 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t8
private theorem n1089_0_0j9 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_0_0v (by simp) n1089_0_0t9
private theorem n1089_2_0j5 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨203,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_2_0v (by simp) n1089_2_0t5
private theorem n1089_9_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨22934847871,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_9_0v (by simp) n1089_9_0t10
private theorem n1089_9_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨22934847871,45298483200,by decide,by decide⟩ : ℚ) (⟨106181677,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_9_1v (by simp) n1089_9_1t10
private theorem n1089_8_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨106181677,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_9_0j10 n1089_9_1j10
private theorem n1089_8_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨106181677,209715200,by decide,by decide⟩ : ℚ) (⟨358375519,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_8_1v (by simp) n1089_8_1t10
private theorem n1089_7_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨358375519,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_8_0j10 n1089_8_1j10
private theorem n1089_7_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨358375519,707788800,by decide,by decide⟩ : ℚ) (⟨1659261,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_7_1v (by simp) n1089_7_1t10
private theorem n1089_6_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨1659261,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_7_0j10 n1089_7_1j10
private theorem n1089_6_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1659261,3276800,by decide,by decide⟩ : ℚ) (⟨5600791,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_6_1v (by simp) n1089_6_1t10
private theorem n1089_5_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨5600791,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_6_0j10 n1089_6_1j10
private theorem n1089_5_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨5600791,11059200,by decide,by decide⟩ : ℚ) (⟨25937,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_5_1v (by simp) n1089_5_1t10
private theorem n1089_4_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨25937,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_5_0j10 n1089_5_1j10
private theorem n1089_4_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨25937,51200,by decide,by decide⟩ : ℚ) (⟨87589,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_4_1v (by simp) n1089_4_1t10
private theorem n1089_3_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨87589,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_4_0j10 n1089_4_1j10
private theorem n1089_3_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨87589,172800,by decide,by decide⟩ : ℚ) (⟨203,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_3_1v (by simp) n1089_3_1t10
private theorem n1089_2_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨203,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_3_0j10 n1089_3_1j10
private theorem n1089_2_1j5 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨203,400,by decide,by decide⟩ : ℚ) (⟨2747,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_2_1v (by simp) n1089_2_1t5
private theorem n1089_2_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨203,400,by decide,by decide⟩ : ℚ) (⟨2747,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_2_1v (by simp) n1089_2_1t10
private theorem n1089_1_0j5 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨2747,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1089_2_0j5 n1089_2_1j5
private theorem n1089_1_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨2747,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_2_0j10 n1089_2_1j10
private theorem n1089_1_1j5 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨2747,5400,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_1_1v (by simp) n1089_1_1t5
private theorem n1089_2_2j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨2747,5400,by decide,by decide⟩ : ℚ) (⟨344,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_2_2v (by simp) n1089_2_2t10
private theorem n1089_3_6j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨344,675,by decide,by decide⟩ : ℚ) (⟨88111,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_3_6v (by simp) n1089_3_6t10
private theorem n1089_4_14j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨88111,172800,by decide,by decide⟩ : ℚ) (⟨704989,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_4_14v (by simp) n1089_4_14t10
private theorem n1089_5_30j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨704989,1382400,by decide,by decide⟩ : ℚ) (⟨5640121,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_5_30v (by simp) n1089_5_30t10
private theorem n1089_6_62j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨5640121,11059200,by decide,by decide⟩ : ℚ) (⟨45121393,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_6_62v (by simp) n1089_6_62t10
private theorem n1089_7_126j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨45121393,88473600,by decide,by decide⟩ : ℚ) (⟨360972001,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_7_126v (by simp) n1089_7_126t10
private theorem n1089_7_127j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨360972001,707788800,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1089_7_127v (by simp) n1089_7_127t10
private theorem n1089_6_63j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨45121393,88473600,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_7_126j10 n1089_7_127j10
private theorem n1089_5_31j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨5640121,11059200,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_6_62j10 n1089_6_63j10
private theorem n1089_4_15j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨704989,1382400,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_5_30j10 n1089_5_31j10
private theorem n1089_3_7j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨88111,172800,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_4_14j10 n1089_4_15j10
private theorem n1089_2_3j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨344,675,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_3_6j10 n1089_3_7j10
private theorem n1089_1_1j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨2747,5400,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_2_2j10 n1089_2_3j10
private theorem n1089_0_0j5 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1089_1_0j5 n1089_1_1j5
private theorem n1089_0_0j10 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1089_1_0j10 n1089_1_1j10
private theorem n1089_0_0j4 : SpanFeatureComponent (atomOwner ⟨1089,by decide⟩) 101 (⟨1367,2700,by decide,by decide⟩ : ℚ) (⟨51,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion108.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1089_valid endpointValue1090_valid endpointPass1089_4
theorem atomReplay1089 : Numerics.SpanFeatureBounds (atomOwner ⟨1089,by decide⟩) (atomSpan ⟨1089,by decide⟩) (atomLeft ⟨1089,by decide⟩) (atomRight ⟨1089,by decide⟩) := by
  have hs : atomSpan ⟨1089,by decide⟩ = 101 := by decide +kernel
  have hl : atomLeft ⟨1089,by decide⟩ = (⟨1367,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1089,by decide⟩ = (⟨51,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1089_0_0j0
  · exact n1089_0_0j1
  · exact n1089_0_0j2
  · exact n1089_0_0j3
  · exact n1089_0_0j4
  · exact n1089_0_0j5
  · exact n1089_0_0j6
  · exact n1089_0_0j7
  · exact n1089_0_0j8
  · exact n1089_0_0j9
  · exact n1089_0_0j10
private theorem n1090_0_0j0 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t0
private theorem n1090_0_0j1 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t1
private theorem n1090_0_0j2 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t2
private theorem n1090_0_0j3 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t3
private theorem n1090_0_0j6 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes102) n1090_0_0v (fun _ => activeSpan102) n1090_0_0t6
private theorem n1090_0_0j7 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t7
private theorem n1090_0_0j8 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t8
private theorem n1090_0_0j9 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_0_0v (by simp) n1090_0_0t9
private theorem n1090_2_0j5 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨689,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_2_0v (by simp) n1090_2_0t5
private theorem n1090_7_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨14438903,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_7_0v (by simp) n1090_7_0t10
private theorem n1090_7_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨14438903,28311552,by decide,by decide⟩ : ℚ) (⟨45121679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_7_1v (by simp) n1090_7_1t10
private theorem n1090_6_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨45121679,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_7_0j10 n1090_7_1j10
private theorem n1090_6_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨45121679,88473600,by decide,by decide⟩ : ℚ) (⟨5640263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_6_1v (by simp) n1090_6_1t10
private theorem n1090_5_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨5640263,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_6_0j10 n1090_6_1j10
private theorem n1090_5_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨5640263,11059200,by decide,by decide⟩ : ℚ) (⟨705059,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_5_1v (by simp) n1090_5_1t10
private theorem n1090_4_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨705059,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_5_0j10 n1090_5_1j10
private theorem n1090_4_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨705059,1382400,by decide,by decide⟩ : ℚ) (⟨17629,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_4_1v (by simp) n1090_4_1t10
private theorem n1090_3_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨17629,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_4_0j10 n1090_4_1j10
private theorem n1090_3_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨17629,34560,by decide,by decide⟩ : ℚ) (⟨689,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_3_1v (by simp) n1090_3_1t10
private theorem n1090_2_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨689,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_3_0j10 n1090_3_1j10
private theorem n1090_2_1j5 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨689,1350,by decide,by decide⟩ : ℚ) (⟨2761,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_2_1v (by simp) n1090_2_1t5
private theorem n1090_2_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨689,1350,by decide,by decide⟩ : ℚ) (⟨2761,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_2_1v (by simp) n1090_2_1t10
private theorem n1090_1_0j5 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨2761,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1090_2_0j5 n1090_2_1j5
private theorem n1090_1_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨2761,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_2_0j10 n1090_2_1j10
private theorem n1090_1_1j5 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨2761,5400,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_1_1v (by simp) n1090_1_1t5
private theorem n1090_2_2j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨2761,5400,by decide,by decide⟩ : ℚ) (⟨41,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_2_2v (by simp) n1090_2_2t10
private theorem n1090_3_6j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨41,80,by decide,by decide⟩ : ℚ) (⟨88667,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_3_6v (by simp) n1090_3_6t10
private theorem n1090_4_14j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨88667,172800,by decide,by decide⟩ : ℚ) (⟨26287,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_4_14v (by simp) n1090_4_14t10
private theorem n1090_5_30j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨26287,51200,by decide,by decide⟩ : ℚ) (⟨5679593,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_5_30v (by simp) n1090_5_30t10
private theorem n1090_6_62j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨5679593,11059200,by decide,by decide⟩ : ℚ) (⟨67323,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_6_62v (by simp) n1090_6_62t10
private theorem n1090_7_126j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨67323,131072,by decide,by decide⟩ : ℚ) (⟨363569057,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_7_126v (by simp) n1090_7_126t10
private theorem n1090_8_254j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨363569057,707788800,by decide,by decide⟩ : ℚ) (⟨107727827,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_8_254v (by simp) n1090_8_254t10
private theorem n1090_9_510j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨107727827,209715200,by decide,by decide⟩ : ℚ) (⟨23269604993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_9_510v (by simp) n1090_9_510t10
private theorem n1090_9_511j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨23269604993,45298483200,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1090_9_511v (by simp) n1090_9_511t10
private theorem n1090_8_255j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨107727827,209715200,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_9_510j10 n1090_9_511j10
private theorem n1090_7_127j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨363569057,707788800,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_8_254j10 n1090_8_255j10
private theorem n1090_6_63j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨67323,131072,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_7_126j10 n1090_7_127j10
private theorem n1090_5_31j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨5679593,11059200,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_6_62j10 n1090_6_63j10
private theorem n1090_4_15j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨26287,51200,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_5_30j10 n1090_5_31j10
private theorem n1090_3_7j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨88667,172800,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_4_14j10 n1090_4_15j10
private theorem n1090_2_3j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨41,80,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_3_6j10 n1090_3_7j10
private theorem n1090_1_1j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨2761,5400,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_2_2j10 n1090_2_3j10
private theorem n1090_0_0j5 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1090_1_0j5 n1090_1_1j5
private theorem n1090_0_0j10 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1090_1_0j10 n1090_1_1j10
private theorem n1090_0_0j4 : SpanFeatureComponent (atomOwner ⟨1090,by decide⟩) 102 (⟨51,100,by decide,by decide⟩ : ℚ) (⟨1387,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion109.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1090_valid endpointValue1091_valid endpointPass1090_4
theorem atomReplay1090 : Numerics.SpanFeatureBounds (atomOwner ⟨1090,by decide⟩) (atomSpan ⟨1090,by decide⟩) (atomLeft ⟨1090,by decide⟩) (atomRight ⟨1090,by decide⟩) := by
  have hs : atomSpan ⟨1090,by decide⟩ = 102 := by decide +kernel
  have hl : atomLeft ⟨1090,by decide⟩ = (⟨51,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1090,by decide⟩ = (⟨1387,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1090_0_0j0
  · exact n1090_0_0j1
  · exact n1090_0_0j2
  · exact n1090_0_0j3
  · exact n1090_0_0j4
  · exact n1090_0_0j5
  · exact n1090_0_0j6
  · exact n1090_0_0j7
  · exact n1090_0_0j8
  · exact n1090_0_0j9
  · exact n1090_0_0j10
private theorem n1091_0_0j0 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t0
private theorem n1091_0_0j1 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t1
private theorem n1091_0_0j2 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t2
private theorem n1091_0_0j3 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t3
private theorem n1091_0_0j6 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes102) n1091_0_0v (fun _ => activeSpan102) n1091_0_0t6
private theorem n1091_0_0j7 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t7
private theorem n1091_0_0j8 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t8
private theorem n1091_0_0j9 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_0_0v (by simp) n1091_0_0t9
private theorem n1091_1_0j5 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨2779,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_1_0v (by simp) n1091_1_0t5
private theorem n1091_8_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨861866349,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_8_0v (by simp) n1091_8_0t10
private theorem n1091_8_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨861866349,1677721600,by decide,by decide⟩ : ℚ) (⟨581769587,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_8_1v (by simp) n1091_8_1t10
private theorem n1091_7_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨581769587,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_8_0j10 n1091_8_1j10
private theorem n1091_7_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨581769587,1132462080,by decide,by decide⟩ : ℚ) (⟨13467341,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_7_1v (by simp) n1091_7_1t10
private theorem n1091_6_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨13467341,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_7_0j10 n1091_7_1j10
private theorem n1091_6_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨13467341,26214400,by decide,by decide⟩ : ℚ) (⟨45455311,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_6_1v (by simp) n1091_6_1t10
private theorem n1091_5_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨45455311,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_6_0j10 n1091_6_1j10
private theorem n1091_5_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨45455311,88473600,by decide,by decide⟩ : ℚ) (⟨210469,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_5_1v (by simp) n1091_5_1t10
private theorem n1091_4_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨210469,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_5_0j10 n1091_5_1j10
private theorem n1091_4_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨210469,409600,by decide,by decide⟩ : ℚ) (⟨142103,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_4_1v (by simp) n1091_4_1t10
private theorem n1091_3_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨142103,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_4_0j10 n1091_4_1j10
private theorem n1091_3_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨142103,276480,by decide,by decide⟩ : ℚ) (⟨3291,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_3_1v (by simp) n1091_3_1t10
private theorem n1091_2_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨3291,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_3_0j10 n1091_3_1j10
private theorem n1091_2_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨3291,6400,by decide,by decide⟩ : ℚ) (⟨2779,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_2_1v (by simp) n1091_2_1t10
private theorem n1091_1_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨2779,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_2_0j10 n1091_2_1j10
private theorem n1091_1_1j5 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨2779,5400,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_1_1v (by simp) n1091_1_1t5
private theorem n1091_1_1j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨2779,5400,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1091_1_1v (by simp) n1091_1_1t10
private theorem n1091_0_0j5 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1091_1_0j5 n1091_1_1j5
private theorem n1091_0_0j10 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1091_1_0j10 n1091_1_1j10
private theorem n1091_0_0j4 : SpanFeatureComponent (atomOwner ⟨1091,by decide⟩) 102 (⟨1387,2700,by decide,by decide⟩ : ℚ) (⟨103,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion109.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1091_valid endpointValue1092_valid endpointPass1091_4
theorem atomReplay1091 : Numerics.SpanFeatureBounds (atomOwner ⟨1091,by decide⟩) (atomSpan ⟨1091,by decide⟩) (atomLeft ⟨1091,by decide⟩) (atomRight ⟨1091,by decide⟩) := by
  have hs : atomSpan ⟨1091,by decide⟩ = 102 := by decide +kernel
  have hl : atomLeft ⟨1091,by decide⟩ = (⟨1387,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1091,by decide⟩ = (⟨103,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1091_0_0j0
  · exact n1091_0_0j1
  · exact n1091_0_0j2
  · exact n1091_0_0j3
  · exact n1091_0_0j4
  · exact n1091_0_0j5
  · exact n1091_0_0j6
  · exact n1091_0_0j7
  · exact n1091_0_0j8
  · exact n1091_0_0j9
  · exact n1091_0_0j10
private theorem n1092_0_0j0 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t0
private theorem n1092_0_0j1 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t1
private theorem n1092_0_0j2 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t2
private theorem n1092_0_0j3 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t3
private theorem n1092_0_0j5 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t5
private theorem n1092_0_0j6 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes103) n1092_0_0v (fun _ => activeSpan103) n1092_0_0t6
private theorem n1092_0_0j7 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t7
private theorem n1092_0_0j8 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t8
private theorem n1092_0_0j9 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_0_0v (by simp) n1092_0_0t9
private theorem n1092_1_0j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨2783,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_1_0v (by simp) n1092_1_0t10
private theorem n1092_2_2j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨2783,5400,by decide,by decide⟩ : ℚ) (⟨3301,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_2_2v (by simp) n1092_2_2t10
private theorem n1092_3_6j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨3301,6400,by decide,by decide⟩ : ℚ) (⟨713357,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_3_6v (by simp) n1092_3_6t10
private theorem n1092_4_14j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨713357,1382400,by decide,by decide⟩ : ℚ) (⟨211419,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_4_14v (by simp) n1092_4_14t10
private theorem n1092_5_30j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨211419,409600,by decide,by decide⟩ : ℚ) (⟨45672497,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_5_30v (by simp) n1092_5_30t10
private theorem n1092_6_62j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨45672497,88473600,by decide,by decide⟩ : ℚ) (⟨13533491,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_6_62v (by simp) n1092_6_62t10
private theorem n1092_7_126j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨13533491,26214400,by decide,by decide⟩ : ℚ) (⟨2923331777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_7_126v (by simp) n1092_7_126t10
private theorem n1092_8_254j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨2923331777,5662310400,by decide,by decide⟩ : ℚ) (⟨866186899,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_8_254v (by simp) n1092_8_254t10
private theorem n1092_8_255j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨866186899,1677721600,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1092_8_255v (by simp) n1092_8_255t10
private theorem n1092_7_127j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨2923331777,5662310400,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_8_254j10 n1092_8_255j10
private theorem n1092_6_63j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨13533491,26214400,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_7_126j10 n1092_7_127j10
private theorem n1092_5_31j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨45672497,88473600,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_6_62j10 n1092_6_63j10
private theorem n1092_4_15j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨211419,409600,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_5_30j10 n1092_5_31j10
private theorem n1092_3_7j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨713357,1382400,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_4_14j10 n1092_4_15j10
private theorem n1092_2_3j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨3301,6400,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_3_6j10 n1092_3_7j10
private theorem n1092_1_1j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨2783,5400,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_2_2j10 n1092_2_3j10
private theorem n1092_0_0j10 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1092_1_0j10 n1092_1_1j10
private theorem n1092_0_0j4 : SpanFeatureComponent (atomOwner ⟨1092,by decide⟩) 103 (⟨103,200,by decide,by decide⟩ : ℚ) (⟨697,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion110.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1092_valid endpointValue1093_valid endpointPass1092_4
theorem atomReplay1092 : Numerics.SpanFeatureBounds (atomOwner ⟨1092,by decide⟩) (atomSpan ⟨1092,by decide⟩) (atomLeft ⟨1092,by decide⟩) (atomRight ⟨1092,by decide⟩) := by
  have hs : atomSpan ⟨1092,by decide⟩ = 103 := by decide +kernel
  have hl : atomLeft ⟨1092,by decide⟩ = (⟨103,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1092,by decide⟩ = (⟨697,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1092_0_0j0
  · exact n1092_0_0j1
  · exact n1092_0_0j2
  · exact n1092_0_0j3
  · exact n1092_0_0j4
  · exact n1092_0_0j5
  · exact n1092_0_0j6
  · exact n1092_0_0j7
  · exact n1092_0_0j8
  · exact n1092_0_0j9
  · exact n1092_0_0j10
private theorem n1093_0_0j0 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t0
private theorem n1093_0_0j1 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t1
private theorem n1093_0_0j2 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t2
private theorem n1093_0_0j3 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t3
private theorem n1093_0_0j6 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes103) n1093_0_0v (fun _ => activeSpan103) n1093_0_0t6
private theorem n1093_0_0j7 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t7
private theorem n1093_0_0j8 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t8
private theorem n1093_0_0j9 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_0_0v (by simp) n1093_0_0t9
private theorem n1093_3_0j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨89317,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_3_0v (by simp) n1093_3_0t5
private theorem n1093_9_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨23387832703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_9_0v (by simp) n1093_9_0t10
private theorem n1093_9_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨23387832703,45298483200,by decide,by decide⟩ : ℚ) (⟨108278829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_9_1v (by simp) n1093_9_1t10
private theorem n1093_8_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨108278829,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_9_0j10 n1093_9_1j10
private theorem n1093_8_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨108278829,209715200,by decide,by decide⟩ : ℚ) (⟨365453407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_8_1v (by simp) n1093_8_1t10
private theorem n1093_7_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨365453407,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_8_0j10 n1093_8_1j10
private theorem n1093_7_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨365453407,707788800,by decide,by decide⟩ : ℚ) (⟨1692029,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_7_1v (by simp) n1093_7_1t10
private theorem n1093_6_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨1692029,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_7_0j10 n1093_7_1j10
private theorem n1093_6_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨1692029,3276800,by decide,by decide⟩ : ℚ) (⟨5711383,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_6_1v (by simp) n1093_6_1t10
private theorem n1093_5_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨5711383,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_6_0j10 n1093_6_1j10
private theorem n1093_5_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨5711383,11059200,by decide,by decide⟩ : ℚ) (⟨26449,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_5_1v (by simp) n1093_5_1t10
private theorem n1093_4_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨26449,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_5_0j10 n1093_5_1j10
private theorem n1093_4_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨26449,51200,by decide,by decide⟩ : ℚ) (⟨89317,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_4_1v (by simp) n1093_4_1t10
private theorem n1093_3_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨89317,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_4_0j10 n1093_4_1j10
private theorem n1093_3_1j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨89317,172800,by decide,by decide⟩ : ℚ) (⟨207,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_3_1v (by simp) n1093_3_1t5
private theorem n1093_3_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨89317,172800,by decide,by decide⟩ : ℚ) (⟨207,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_3_1v (by simp) n1093_3_1t10
private theorem n1093_2_0j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨207,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1093_3_0j5 n1093_3_1j5
private theorem n1093_2_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨207,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_3_0j10 n1093_3_1j10
private theorem n1093_2_1j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨207,400,by decide,by decide⟩ : ℚ) (⟨2801,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_2_1v (by simp) n1093_2_1t5
private theorem n1093_2_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨207,400,by decide,by decide⟩ : ℚ) (⟨2801,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_2_1v (by simp) n1093_2_1t10
private theorem n1093_1_0j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨2801,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1093_2_0j5 n1093_2_1j5
private theorem n1093_1_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨2801,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_2_0j10 n1093_2_1j10
private theorem n1093_1_1j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨2801,5400,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_1_1v (by simp) n1093_1_1t5
private theorem n1093_2_2j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨2801,5400,by decide,by decide⟩ : ℚ) (⟨1403,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_2_2v (by simp) n1093_2_2t10
private theorem n1093_3_6j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨1403,2700,by decide,by decide⟩ : ℚ) (⟨89839,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_3_6v (by simp) n1093_3_6t10
private theorem n1093_4_14j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨89839,172800,by decide,by decide⟩ : ℚ) (⟨718813,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_4_14v (by simp) n1093_4_14t10
private theorem n1093_5_30j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨718813,1382400,by decide,by decide⟩ : ℚ) (⟨5750713,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_5_30v (by simp) n1093_5_30t10
private theorem n1093_6_62j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨5750713,11059200,by decide,by decide⟩ : ℚ) (⟨46006129,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_6_62v (by simp) n1093_6_62t10
private theorem n1093_7_126j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨46006129,88473600,by decide,by decide⟩ : ℚ) (⟨368049889,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_7_126v (by simp) n1093_7_126t10
private theorem n1093_7_127j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨368049889,707788800,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1093_7_127v (by simp) n1093_7_127t10
private theorem n1093_6_63j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨46006129,88473600,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_7_126j10 n1093_7_127j10
private theorem n1093_5_31j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨5750713,11059200,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_6_62j10 n1093_6_63j10
private theorem n1093_4_15j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨718813,1382400,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_5_30j10 n1093_5_31j10
private theorem n1093_3_7j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨89839,172800,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_4_14j10 n1093_4_15j10
private theorem n1093_2_3j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨1403,2700,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_3_6j10 n1093_3_7j10
private theorem n1093_1_1j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨2801,5400,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_2_2j10 n1093_2_3j10
private theorem n1093_0_0j5 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1093_1_0j5 n1093_1_1j5
private theorem n1093_0_0j10 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1093_1_0j10 n1093_1_1j10
private theorem n1093_0_0j4 : SpanFeatureComponent (atomOwner ⟨1093,by decide⟩) 103 (⟨697,1350,by decide,by decide⟩ : ℚ) (⟨13,25,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion110.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1093_valid endpointValue1094_valid endpointPass1093_4
theorem atomReplay1093 : Numerics.SpanFeatureBounds (atomOwner ⟨1093,by decide⟩) (atomSpan ⟨1093,by decide⟩) (atomLeft ⟨1093,by decide⟩) (atomRight ⟨1093,by decide⟩) := by
  have hs : atomSpan ⟨1093,by decide⟩ = 103 := by decide +kernel
  have hl : atomLeft ⟨1093,by decide⟩ = (⟨697,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1093,by decide⟩ = (⟨13,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1093_0_0j0
  · exact n1093_0_0j1
  · exact n1093_0_0j2
  · exact n1093_0_0j3
  · exact n1093_0_0j4
  · exact n1093_0_0j5
  · exact n1093_0_0j6
  · exact n1093_0_0j7
  · exact n1093_0_0j8
  · exact n1093_0_0j9
  · exact n1093_0_0j10
private theorem n1094_0_0j0 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t0
private theorem n1094_0_0j1 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t1
private theorem n1094_0_0j2 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t2
private theorem n1094_0_0j3 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t3
private theorem n1094_0_0j6 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes104) n1094_0_0v (fun _ => activeSpan104) n1094_0_0t6
private theorem n1094_0_0j7 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t7
private theorem n1094_0_0j8 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t8
private theorem n1094_0_0j9 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_0_0v (by simp) n1094_0_0t9
private theorem n1094_2_0j5 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨281,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_2_0v (by simp) n1094_2_0t5
private theorem n1094_7_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨368050463,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_7_0v (by simp) n1094_7_0t10
private theorem n1094_7_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨368050463,707788800,by decide,by decide⟩ : ℚ) (⟨9201283,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_7_1v (by simp) n1094_7_1t10
private theorem n1094_6_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨9201283,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_7_0j10 n1094_7_1j10
private theorem n1094_6_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨9201283,17694720,by decide,by decide⟩ : ℚ) (⟨1150171,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_6_1v (by simp) n1094_6_1t10
private theorem n1094_5_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨1150171,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_6_0j10 n1094_6_1j10
private theorem n1094_5_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨1150171,2211840,by decide,by decide⟩ : ℚ) (⟨718883,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_5_1v (by simp) n1094_5_1t10
private theorem n1094_4_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨718883,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_5_0j10 n1094_5_1j10
private theorem n1094_4_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨718883,1382400,by decide,by decide⟩ : ℚ) (⟨89873,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_4_1v (by simp) n1094_4_1t10
private theorem n1094_3_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨89873,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_4_0j10 n1094_4_1j10
private theorem n1094_3_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨89873,172800,by decide,by decide⟩ : ℚ) (⟨281,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_3_1v (by simp) n1094_3_1t10
private theorem n1094_2_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨281,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_3_0j10 n1094_3_1j10
private theorem n1094_2_1j5 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨281,540,by decide,by decide⟩ : ℚ) (⟨563,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_2_1v (by simp) n1094_2_1t5
private theorem n1094_2_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨281,540,by decide,by decide⟩ : ℚ) (⟨563,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_2_1v (by simp) n1094_2_1t10
private theorem n1094_1_0j5 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨563,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1094_2_0j5 n1094_2_1j5
private theorem n1094_1_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨563,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_2_0j10 n1094_2_1j10
private theorem n1094_1_1j5 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨563,1080,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_1_1v (by simp) n1094_1_1t5
private theorem n1094_2_2j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨563,1080,by decide,by decide⟩ : ℚ) (⟨209,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_2_2v (by simp) n1094_2_2t10
private theorem n1094_3_6j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨209,400,by decide,by decide⟩ : ℚ) (⟨18079,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_3_6v (by simp) n1094_3_6t10
private theorem n1094_4_14j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨18079,34560,by decide,by decide⟩ : ℚ) (⟨26799,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_4_14v (by simp) n1094_4_14t10
private theorem n1094_5_30j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨26799,51200,by decide,by decide⟩ : ℚ) (⟨1158037,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_5_30v (by simp) n1094_5_30t10
private theorem n1094_6_62j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨1158037,2211840,by decide,by decide⟩ : ℚ) (⟨1715843,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_6_62v (by simp) n1094_6_62t10
private theorem n1094_7_126j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨1715843,3276800,by decide,by decide⟩ : ℚ) (⟨74129389,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_7_126v (by simp) n1094_7_126t10
private theorem n1094_8_254j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨74129389,141557760,by decide,by decide⟩ : ℚ) (⟨109824979,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_8_254v (by simp) n1094_8_254t10
private theorem n1094_9_510j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨109824979,209715200,by decide,by decide⟩ : ℚ) (⟨948903593,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_9_510v (by simp) n1094_9_510t10
private theorem n1094_9_511j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨948903593,1811939328,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1094_9_511v (by simp) n1094_9_511t10
private theorem n1094_8_255j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨109824979,209715200,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_9_510j10 n1094_9_511j10
private theorem n1094_7_127j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨74129389,141557760,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_8_254j10 n1094_8_255j10
private theorem n1094_6_63j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨1715843,3276800,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_7_126j10 n1094_7_127j10
private theorem n1094_5_31j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨1158037,2211840,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_6_62j10 n1094_6_63j10
private theorem n1094_4_15j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨26799,51200,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_5_30j10 n1094_5_31j10
private theorem n1094_3_7j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨18079,34560,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_4_14j10 n1094_4_15j10
private theorem n1094_2_3j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨209,400,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_3_6j10 n1094_3_7j10
private theorem n1094_1_1j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨563,1080,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_2_2j10 n1094_2_3j10
private theorem n1094_0_0j5 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1094_1_0j5 n1094_1_1j5
private theorem n1094_0_0j10 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1094_1_0j10 n1094_1_1j10
private theorem n1094_0_0j4 : SpanFeatureComponent (atomOwner ⟨1094,by decide⟩) 104 (⟨13,25,by decide,by decide⟩ : ℚ) (⟨707,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion111.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1094_valid endpointValue1095_valid endpointPass1094_4
theorem atomReplay1094 : Numerics.SpanFeatureBounds (atomOwner ⟨1094,by decide⟩) (atomSpan ⟨1094,by decide⟩) (atomLeft ⟨1094,by decide⟩) (atomRight ⟨1094,by decide⟩) := by
  have hs : atomSpan ⟨1094,by decide⟩ = 104 := by decide +kernel
  have hl : atomLeft ⟨1094,by decide⟩ = (⟨13,25,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1094,by decide⟩ = (⟨707,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1094_0_0j0
  · exact n1094_0_0j1
  · exact n1094_0_0j2
  · exact n1094_0_0j3
  · exact n1094_0_0j4
  · exact n1094_0_0j5
  · exact n1094_0_0j6
  · exact n1094_0_0j7
  · exact n1094_0_0j8
  · exact n1094_0_0j9
  · exact n1094_0_0j10
private theorem n1095_0_0j0 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t0
private theorem n1095_0_0j1 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t1
private theorem n1095_0_0j2 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t2
private theorem n1095_0_0j3 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t3
private theorem n1095_0_0j6 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes104) n1095_0_0v (fun _ => activeSpan104) n1095_0_0t6
private theorem n1095_0_0j7 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t7
private theorem n1095_0_0j8 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t8
private theorem n1095_0_0j9 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_0_0v (by simp) n1095_0_0t9
private theorem n1095_2_0j5 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨671,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_2_0v (by simp) n1095_2_0t5
private theorem n1095_8_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨175728713,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_8_0v (by simp) n1095_8_0t10
private theorem n1095_8_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨175728713,335544320,by decide,by decide⟩ : ℚ) (⟨2965471039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_8_1v (by simp) n1095_8_1t10
private theorem n1095_7_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨2965471039,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_8_0j10 n1095_8_1j10
private theorem n1095_7_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨2965471039,5662310400,by decide,by decide⟩ : ℚ) (⟨2745897,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_7_1v (by simp) n1095_7_1t10
private theorem n1095_6_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨2745897,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_7_0j10 n1095_7_1j10
private theorem n1095_6_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨2745897,5242880,by decide,by decide⟩ : ℚ) (⟨46340047,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_6_1v (by simp) n1095_6_1t10
private theorem n1095_5_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨46340047,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_6_0j10 n1095_6_1j10
private theorem n1095_5_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨46340047,88473600,by decide,by decide⟩ : ℚ) (⟨42913,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_5_1v (by simp) n1095_5_1t10
private theorem n1095_4_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨42913,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_5_0j10 n1095_5_1j10
private theorem n1095_4_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨42913,81920,by decide,by decide⟩ : ℚ) (⟨724339,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_4_1v (by simp) n1095_4_1t10
private theorem n1095_3_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨724339,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_4_0j10 n1095_4_1j10
private theorem n1095_3_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨724339,1382400,by decide,by decide⟩ : ℚ) (⟨671,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_3_1v (by simp) n1095_3_1t10
private theorem n1095_2_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨671,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_3_0j10 n1095_3_1j10
private theorem n1095_2_1j5 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨671,1280,by decide,by decide⟩ : ℚ) (⟨2833,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_2_1v (by simp) n1095_2_1t5
private theorem n1095_2_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨671,1280,by decide,by decide⟩ : ℚ) (⟨2833,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_2_1v (by simp) n1095_2_1t10
private theorem n1095_1_0j5 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨2833,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1095_2_0j5 n1095_2_1j5
private theorem n1095_1_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨2833,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_2_0j10 n1095_2_1j10
private theorem n1095_1_1j5 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨2833,5400,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_1_1v (by simp) n1095_1_1t5
private theorem n1095_1_1j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨2833,5400,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1095_1_1v (by simp) n1095_1_1t10
private theorem n1095_0_0j5 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1095_1_0j5 n1095_1_1j5
private theorem n1095_0_0j10 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1095_1_0j10 n1095_1_1j10
private theorem n1095_0_0j4 : SpanFeatureComponent (atomOwner ⟨1095,by decide⟩) 104 (⟨707,1350,by decide,by decide⟩ : ℚ) (⟨21,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion111.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1095_valid endpointValue1096_valid endpointPass1095_4
theorem atomReplay1095 : Numerics.SpanFeatureBounds (atomOwner ⟨1095,by decide⟩) (atomSpan ⟨1095,by decide⟩) (atomLeft ⟨1095,by decide⟩) (atomRight ⟨1095,by decide⟩) := by
  have hs : atomSpan ⟨1095,by decide⟩ = 104 := by decide +kernel
  have hl : atomLeft ⟨1095,by decide⟩ = (⟨707,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1095,by decide⟩ = (⟨21,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1095_0_0j0
  · exact n1095_0_0j1
  · exact n1095_0_0j2
  · exact n1095_0_0j3
  · exact n1095_0_0j4
  · exact n1095_0_0j5
  · exact n1095_0_0j6
  · exact n1095_0_0j7
  · exact n1095_0_0j8
  · exact n1095_0_0j9
  · exact n1095_0_0j10
private theorem n1096_0_0j0 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t0
private theorem n1096_0_0j1 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t1
private theorem n1096_0_0j2 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t2
private theorem n1096_0_0j3 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t3
private theorem n1096_0_0j5 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t5
private theorem n1096_0_0j6 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes105) n1096_0_0v (fun _ => activeSpan105) n1096_0_0t6
private theorem n1096_0_0j7 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t7
private theorem n1096_0_0j8 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t8
private theorem n1096_0_0j9 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_0_0v (by simp) n1096_0_0t9
private theorem n1096_1_0j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨2837,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_1_0v (by simp) n1096_1_0t10
private theorem n1096_2_2j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2837,5400,by decide,by decide⟩ : ℚ) (⟨673,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_2_2v (by simp) n1096_2_2t10
private theorem n1096_3_6j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨673,1280,by decide,by decide⟩ : ℚ) (⟨727181,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_3_6v (by simp) n1096_3_6t10
private theorem n1096_4_14j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨727181,1382400,by decide,by decide⟩ : ℚ) (⟨43103,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_4_14v (by simp) n1096_4_14t10
private theorem n1096_5_30j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨43103,81920,by decide,by decide⟩ : ℚ) (⟨46557233,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_5_30v (by simp) n1096_5_30t10
private theorem n1096_6_62j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨46557233,88473600,by decide,by decide⟩ : ℚ) (⟨2759127,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_6_62v (by simp) n1096_6_62t10
private theorem n1096_7_126j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2759127,5242880,by decide,by decide⟩ : ℚ) (⟨2979954881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_7_126v (by simp) n1096_7_126t10
private theorem n1096_8_254j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2979954881,5662310400,by decide,by decide⟩ : ℚ) (⟨176592823,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_8_254v (by simp) n1096_8_254t10
private theorem n1096_8_255j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨176592823,335544320,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1096_8_255v (by simp) n1096_8_255t10
private theorem n1096_7_127j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2979954881,5662310400,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_8_254j10 n1096_8_255j10
private theorem n1096_6_63j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2759127,5242880,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_7_126j10 n1096_7_127j10
private theorem n1096_5_31j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨46557233,88473600,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_6_62j10 n1096_6_63j10
private theorem n1096_4_15j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨43103,81920,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_5_30j10 n1096_5_31j10
private theorem n1096_3_7j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨727181,1382400,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_4_14j10 n1096_4_15j10
private theorem n1096_2_3j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨673,1280,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_3_6j10 n1096_3_7j10
private theorem n1096_1_1j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨2837,5400,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_2_2j10 n1096_2_3j10
private theorem n1096_0_0j10 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1096_1_0j10 n1096_1_1j10
private theorem n1096_0_0j4 : SpanFeatureComponent (atomOwner ⟨1096,by decide⟩) 105 (⟨21,40,by decide,by decide⟩ : ℚ) (⟨1421,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion112.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1096_valid endpointValue1097_valid endpointPass1096_4
theorem atomReplay1096 : Numerics.SpanFeatureBounds (atomOwner ⟨1096,by decide⟩) (atomSpan ⟨1096,by decide⟩) (atomLeft ⟨1096,by decide⟩) (atomRight ⟨1096,by decide⟩) := by
  have hs : atomSpan ⟨1096,by decide⟩ = 105 := by decide +kernel
  have hl : atomLeft ⟨1096,by decide⟩ = (⟨21,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1096,by decide⟩ = (⟨1421,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1096_0_0j0
  · exact n1096_0_0j1
  · exact n1096_0_0j2
  · exact n1096_0_0j3
  · exact n1096_0_0j4
  · exact n1096_0_0j5
  · exact n1096_0_0j6
  · exact n1096_0_0j7
  · exact n1096_0_0j8
  · exact n1096_0_0j9
  · exact n1096_0_0j10
private theorem n1097_0_0j0 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t0
private theorem n1097_0_0j1 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t1
private theorem n1097_0_0j2 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t2
private theorem n1097_0_0j3 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t3
private theorem n1097_0_0j6 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes105) n1097_0_0v (fun _ => activeSpan105) n1097_0_0t6
private theorem n1097_0_0j7 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t7
private theorem n1097_0_0j8 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t8
private theorem n1097_0_0j9 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_0_0v (by simp) n1097_0_0t9
private theorem n1097_3_0j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨18209,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_3_0v (by simp) n1097_3_0t5
private theorem n1097_9_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨4768163507,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_9_0v (by simp) n1097_9_0t10
private theorem n1097_9_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨4768163507,9059696640,by decide,by decide⟩ : ℚ) (⟨110375981,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_9_1v (by simp) n1097_9_1t10
private theorem n1097_8_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨110375981,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_9_0j10 n1097_9_1j10
private theorem n1097_8_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨110375981,209715200,by decide,by decide⟩ : ℚ) (⟨74506259,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_8_1v (by simp) n1097_8_1t10
private theorem n1097_7_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨74506259,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_8_0j10 n1097_8_1j10
private theorem n1097_7_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨74506259,141557760,by decide,by decide⟩ : ℚ) (⟨1724797,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_7_1v (by simp) n1097_7_1t10
private theorem n1097_6_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨1724797,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_7_0j10 n1097_7_1j10
private theorem n1097_6_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1724797,3276800,by decide,by decide⟩ : ℚ) (⟨232879,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_6_1v (by simp) n1097_6_1t10
private theorem n1097_5_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨232879,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_6_0j10 n1097_6_1j10
private theorem n1097_5_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨232879,442368,by decide,by decide⟩ : ℚ) (⟨26961,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_5_1v (by simp) n1097_5_1t10
private theorem n1097_4_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨26961,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_5_0j10 n1097_5_1j10
private theorem n1097_4_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨26961,51200,by decide,by decide⟩ : ℚ) (⟨18209,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_4_1v (by simp) n1097_4_1t10
private theorem n1097_3_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨18209,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_4_0j10 n1097_4_1j10
private theorem n1097_3_1j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨18209,34560,by decide,by decide⟩ : ℚ) (⟨211,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_3_1v (by simp) n1097_3_1t5
private theorem n1097_3_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨18209,34560,by decide,by decide⟩ : ℚ) (⟨211,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_3_1v (by simp) n1097_3_1t10
private theorem n1097_2_0j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨211,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1097_3_0j5 n1097_3_1j5
private theorem n1097_2_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨211,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_3_0j10 n1097_3_1j10
private theorem n1097_2_1j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨211,400,by decide,by decide⟩ : ℚ) (⟨571,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_2_1v (by simp) n1097_2_1t5
private theorem n1097_2_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨211,400,by decide,by decide⟩ : ℚ) (⟨571,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_2_1v (by simp) n1097_2_1t10
private theorem n1097_1_0j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨571,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1097_2_0j5 n1097_2_1j5
private theorem n1097_1_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨571,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_2_0j10 n1097_2_1j10
private theorem n1097_1_1j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨571,1080,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_1_1v (by simp) n1097_1_1t5
private theorem n1097_2_2j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨571,1080,by decide,by decide⟩ : ℚ) (⟨143,270,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_2_2v (by simp) n1097_2_2t10
private theorem n1097_3_6j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨143,270,by decide,by decide⟩ : ℚ) (⟨91567,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_3_6v (by simp) n1097_3_6t10
private theorem n1097_4_14j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨91567,172800,by decide,by decide⟩ : ℚ) (⟨732637,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_4_14v (by simp) n1097_4_14t10
private theorem n1097_5_30j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨732637,1382400,by decide,by decide⟩ : ℚ) (⟨1172261,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_5_30v (by simp) n1097_5_30t10
private theorem n1097_6_62j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1172261,2211840,by decide,by decide⟩ : ℚ) (⟨9378173,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_6_62v (by simp) n1097_6_62t10
private theorem n1097_6_63j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨9378173,17694720,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1097_6_63v (by simp) n1097_6_63t10
private theorem n1097_5_31j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1172261,2211840,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_6_62j10 n1097_6_63j10
private theorem n1097_4_15j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨732637,1382400,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_5_30j10 n1097_5_31j10
private theorem n1097_3_7j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨91567,172800,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_4_14j10 n1097_4_15j10
private theorem n1097_2_3j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨143,270,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_3_6j10 n1097_3_7j10
private theorem n1097_1_1j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨571,1080,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_2_2j10 n1097_2_3j10
private theorem n1097_0_0j5 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1097_1_0j5 n1097_1_1j5
private theorem n1097_0_0j10 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1097_1_0j10 n1097_1_1j10
private theorem n1097_0_0j4 : SpanFeatureComponent (atomOwner ⟨1097,by decide⟩) 105 (⟨1421,2700,by decide,by decide⟩ : ℚ) (⟨53,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion112.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1097_valid endpointValue1098_valid endpointPass1097_4
theorem atomReplay1097 : Numerics.SpanFeatureBounds (atomOwner ⟨1097,by decide⟩) (atomSpan ⟨1097,by decide⟩) (atomLeft ⟨1097,by decide⟩) (atomRight ⟨1097,by decide⟩) := by
  have hs : atomSpan ⟨1097,by decide⟩ = 105 := by decide +kernel
  have hl : atomLeft ⟨1097,by decide⟩ = (⟨1421,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1097,by decide⟩ = (⟨53,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1097_0_0j0
  · exact n1097_0_0j1
  · exact n1097_0_0j2
  · exact n1097_0_0j3
  · exact n1097_0_0j4
  · exact n1097_0_0j5
  · exact n1097_0_0j6
  · exact n1097_0_0j7
  · exact n1097_0_0j8
  · exact n1097_0_0j9
  · exact n1097_0_0j10
private theorem n1098_0_0j0 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t0
private theorem n1098_0_0j1 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t1
private theorem n1098_0_0j2 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t2
private theorem n1098_0_0j3 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t3
private theorem n1098_0_0j6 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes106) n1098_0_0v (fun _ => activeSpan106) n1098_0_0t6
private theorem n1098_0_0j7 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t7
private theorem n1098_0_0j8 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t8
private theorem n1098_0_0j9 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_0_0v (by simp) n1098_0_0t9
private theorem n1098_1_0j5 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨358,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_1_0v (by simp) n1098_1_0t5
private theorem n1098_8_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨24008197247,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_8_0v (by simp) n1098_8_0t10
private theorem n1098_8_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨24008197247,45298483200,by decide,by decide⟩ : ℚ) (⟨3001025087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_8_1v (by simp) n1098_8_1t10
private theorem n1098_7_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨3001025087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_8_0j10 n1098_8_1j10
private theorem n1098_7_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨3001025087,5662310400,by decide,by decide⟩ : ℚ) (⟨375128351,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_7_1v (by simp) n1098_7_1t10
private theorem n1098_6_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨375128351,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_7_0j10 n1098_7_1j10
private theorem n1098_6_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨375128351,707788800,by decide,by decide⟩ : ℚ) (⟨46891151,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_6_1v (by simp) n1098_6_1t10
private theorem n1098_5_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨46891151,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_6_0j10 n1098_6_1j10
private theorem n1098_5_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨46891151,88473600,by decide,by decide⟩ : ℚ) (⟨5861447,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_5_1v (by simp) n1098_5_1t10
private theorem n1098_4_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨5861447,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_5_0j10 n1098_5_1j10
private theorem n1098_4_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨5861447,11059200,by decide,by decide⟩ : ℚ) (⟨732707,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_4_1v (by simp) n1098_4_1t10
private theorem n1098_3_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨732707,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_4_0j10 n1098_4_1j10
private theorem n1098_3_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨732707,1382400,by decide,by decide⟩ : ℚ) (⟨91601,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_3_1v (by simp) n1098_3_1t10
private theorem n1098_2_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨91601,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_3_0j10 n1098_3_1j10
private theorem n1098_2_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨91601,172800,by decide,by decide⟩ : ℚ) (⟨358,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_2_1v (by simp) n1098_2_1t10
private theorem n1098_1_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨358,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_2_0j10 n1098_2_1j10
private theorem n1098_1_1j5 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨358,675,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_1_1v (by simp) n1098_1_1t5
private theorem n1098_2_2j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨358,675,by decide,by decide⟩ : ℚ) (⟨3397,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_2_2v (by simp) n1098_2_2t10
private theorem n1098_3_6j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨3397,6400,by decide,by decide⟩ : ℚ) (⟨734093,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_3_6v (by simp) n1098_3_6t10
private theorem n1098_4_14j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨734093,1382400,by decide,by decide⟩ : ℚ) (⟨217563,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_4_14v (by simp) n1098_4_14t10
private theorem n1098_5_30j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨217563,409600,by decide,by decide⟩ : ℚ) (⟨46999601,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_5_30v (by simp) n1098_5_30t10
private theorem n1098_6_62j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨46999601,88473600,by decide,by decide⟩ : ℚ) (⟨13926707,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_6_62v (by simp) n1098_6_62t10
private theorem n1098_7_126j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨13926707,26214400,by decide,by decide⟩ : ℚ) (⟨3008266433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_7_126v (by simp) n1098_7_126t10
private theorem n1098_8_254j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨3008266433,5662310400,by decide,by decide⟩ : ℚ) (⟨891352723,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_8_254v (by simp) n1098_8_254t10
private theorem n1098_8_255j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨891352723,1677721600,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1098_8_255v (by simp) n1098_8_255t10
private theorem n1098_7_127j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨3008266433,5662310400,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_8_254j10 n1098_8_255j10
private theorem n1098_6_63j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨13926707,26214400,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_7_126j10 n1098_7_127j10
private theorem n1098_5_31j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨46999601,88473600,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_6_62j10 n1098_6_63j10
private theorem n1098_4_15j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨217563,409600,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_5_30j10 n1098_5_31j10
private theorem n1098_3_7j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨734093,1382400,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_4_14j10 n1098_4_15j10
private theorem n1098_2_3j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨3397,6400,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_3_6j10 n1098_3_7j10
private theorem n1098_1_1j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨358,675,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_2_2j10 n1098_2_3j10
private theorem n1098_0_0j5 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1098_1_0j5 n1098_1_1j5
private theorem n1098_0_0j10 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1098_1_0j10 n1098_1_1j10
private theorem n1098_0_0j4 : SpanFeatureComponent (atomOwner ⟨1098,by decide⟩) 106 (⟨53,100,by decide,by decide⟩ : ℚ) (⟨2869,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion113.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1098_valid endpointValue1099_valid endpointPass1098_4
theorem atomReplay1098 : Numerics.SpanFeatureBounds (atomOwner ⟨1098,by decide⟩) (atomSpan ⟨1098,by decide⟩) (atomLeft ⟨1098,by decide⟩) (atomRight ⟨1098,by decide⟩) := by
  have hs : atomSpan ⟨1098,by decide⟩ = 106 := by decide +kernel
  have hl : atomLeft ⟨1098,by decide⟩ = (⟨53,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1098,by decide⟩ = (⟨2869,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1098_0_0j0
  · exact n1098_0_0j1
  · exact n1098_0_0j2
  · exact n1098_0_0j3
  · exact n1098_0_0j4
  · exact n1098_0_0j5
  · exact n1098_0_0j6
  · exact n1098_0_0j7
  · exact n1098_0_0j8
  · exact n1098_0_0j9
  · exact n1098_0_0j10
private theorem n1099_0_0j0 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t0
private theorem n1099_0_0j1 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t1
private theorem n1099_0_0j2 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t2
private theorem n1099_0_0j3 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t3
private theorem n1099_0_0j6 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes106) n1099_0_0v (fun _ => activeSpan106) n1099_0_0t6
private theorem n1099_0_0j7 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t7
private theorem n1099_0_0j8 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t8
private theorem n1099_0_0j9 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_0_0v (by simp) n1099_0_0t9
private theorem n1099_2_0j5 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨91909,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_2_0v (by simp) n1099_2_0t5
private theorem n1099_8_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨24067309951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_8_0v (by simp) n1099_8_0t10
private theorem n1099_8_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨24067309951,45298483200,by decide,by decide⟩ : ℚ) (⟨111424557,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_8_1v (by simp) n1099_8_1t10
private theorem n1099_7_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨111424557,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_8_0j10 n1099_8_1j10
private theorem n1099_7_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨111424557,209715200,by decide,by decide⟩ : ℚ) (⟨376070239,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_7_1v (by simp) n1099_7_1t10
private theorem n1099_6_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨376070239,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_7_0j10 n1099_7_1j10
private theorem n1099_6_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨376070239,707788800,by decide,by decide⟩ : ℚ) (⟨1741181,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_6_1v (by simp) n1099_6_1t10
private theorem n1099_5_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1741181,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_6_0j10 n1099_6_1j10
private theorem n1099_5_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨1741181,3276800,by decide,by decide⟩ : ℚ) (⟨5877271,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_5_1v (by simp) n1099_5_1t10
private theorem n1099_4_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨5877271,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_5_0j10 n1099_5_1j10
private theorem n1099_4_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨5877271,11059200,by decide,by decide⟩ : ℚ) (⟨27217,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_4_1v (by simp) n1099_4_1t10
private theorem n1099_3_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨27217,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_4_0j10 n1099_4_1j10
private theorem n1099_3_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨27217,51200,by decide,by decide⟩ : ℚ) (⟨91909,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_3_1v (by simp) n1099_3_1t10
private theorem n1099_2_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨91909,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_3_0j10 n1099_3_1j10
private theorem n1099_2_1j5 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨91909,172800,by decide,by decide⟩ : ℚ) (⟨213,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_2_1v (by simp) n1099_2_1t5
private theorem n1099_2_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨91909,172800,by decide,by decide⟩ : ℚ) (⟨213,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_2_1v (by simp) n1099_2_1t10
private theorem n1099_1_0j5 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨213,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1099_2_0j5 n1099_2_1j5
private theorem n1099_1_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨213,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_2_0j10 n1099_2_1j10
private theorem n1099_1_1j5 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨213,400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_1_1v (by simp) n1099_1_1t5
private theorem n1099_2_2j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨213,400,by decide,by decide⟩ : ℚ) (⟨92123,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_2_2v (by simp) n1099_2_2t10
private theorem n1099_3_6j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨92123,172800,by decide,by decide⟩ : ℚ) (⟨27311,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_3_6v (by simp) n1099_3_6t10
private theorem n1099_4_14j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨27311,51200,by decide,by decide⟩ : ℚ) (⟨5900777,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_4_14v (by simp) n1099_4_14t10
private theorem n1099_5_30j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨5900777,11059200,by decide,by decide⟩ : ℚ) (⟨1748611,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_5_30v (by simp) n1099_5_30t10
private theorem n1099_6_62j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨1748611,3276800,by decide,by decide⟩ : ℚ) (⟨377724833,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_6_62v (by simp) n1099_6_62t10
private theorem n1099_7_126j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨377724833,707788800,by decide,by decide⟩ : ℚ) (⟨111922131,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_7_126v (by simp) n1099_7_126t10
private theorem n1099_8_254j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨111922131,209715200,by decide,by decide⟩ : ℚ) (⟨24175574657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_8_254v (by simp) n1099_8_254t10
private theorem n1099_8_255j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨24175574657,45298483200,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1099_8_255v (by simp) n1099_8_255t10
private theorem n1099_7_127j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨111922131,209715200,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_8_254j10 n1099_8_255j10
private theorem n1099_6_63j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨377724833,707788800,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_7_126j10 n1099_7_127j10
private theorem n1099_5_31j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨1748611,3276800,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_6_62j10 n1099_6_63j10
private theorem n1099_4_15j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨5900777,11059200,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_5_30j10 n1099_5_31j10
private theorem n1099_3_7j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨27311,51200,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_4_14j10 n1099_4_15j10
private theorem n1099_2_3j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨92123,172800,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_3_6j10 n1099_3_7j10
private theorem n1099_1_1j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨213,400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_2_2j10 n1099_2_3j10
private theorem n1099_0_0j5 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1099_1_0j5 n1099_1_1j5
private theorem n1099_0_0j10 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1099_1_0j10 n1099_1_1j10
private theorem n1099_0_0j4 : SpanFeatureComponent (atomOwner ⟨1099,by decide⟩) 106 (⟨2869,5400,by decide,by decide⟩ : ℚ) (⟨1441,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion113.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1099_valid endpointValue1100_valid endpointPass1099_4
theorem atomReplay1099 : Numerics.SpanFeatureBounds (atomOwner ⟨1099,by decide⟩) (atomSpan ⟨1099,by decide⟩) (atomLeft ⟨1099,by decide⟩) (atomRight ⟨1099,by decide⟩) := by
  have hs : atomSpan ⟨1099,by decide⟩ = 106 := by decide +kernel
  have hl : atomLeft ⟨1099,by decide⟩ = (⟨2869,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1099,by decide⟩ = (⟨1441,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1099_0_0j0
  · exact n1099_0_0j1
  · exact n1099_0_0j2
  · exact n1099_0_0j3
  · exact n1099_0_0j4
  · exact n1099_0_0j5
  · exact n1099_0_0j6
  · exact n1099_0_0j7
  · exact n1099_0_0j8
  · exact n1099_0_0j9
  · exact n1099_0_0j10
private theorem n1100_0_0j0 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t0
private theorem n1100_0_0j1 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t1
private theorem n1100_0_0j2 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t2
private theorem n1100_0_0j3 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t3
private theorem n1100_0_0j6 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes106) n1100_0_0v (fun _ => activeSpan106) n1100_0_0t6
private theorem n1100_0_0j7 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t7
private theorem n1100_0_0j8 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t8
private theorem n1100_0_0j9 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_0_0v (by simp) n1100_0_0t9
private theorem n1100_2_0j5 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨3419,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_2_0v (by simp) n1100_2_0t5
private theorem n1100_8_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨895420781,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_8_0v (by simp) n1100_8_0t10
private theorem n1100_8_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨895420781,1677721600,by decide,by decide⟩ : ℚ) (⟨3022094143,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_8_1v (by simp) n1100_8_1t10
private theorem n1100_7_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨3022094143,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_8_0j10 n1100_8_1j10
private theorem n1100_7_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨3022094143,5662310400,by decide,by decide⟩ : ℚ) (⟨13991629,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_7_1v (by simp) n1100_7_1t10
private theorem n1100_6_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨13991629,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_7_0j10 n1100_7_1j10
private theorem n1100_6_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨13991629,26214400,by decide,by decide⟩ : ℚ) (⟨47224783,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_6_1v (by simp) n1100_6_1t10
private theorem n1100_5_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨47224783,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_6_0j10 n1100_6_1j10
private theorem n1100_5_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨47224783,88473600,by decide,by decide⟩ : ℚ) (⟨218661,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_5_1v (by simp) n1100_5_1t10
private theorem n1100_4_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨218661,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_5_0j10 n1100_5_1j10
private theorem n1100_4_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨218661,409600,by decide,by decide⟩ : ℚ) (⟨738163,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_4_1v (by simp) n1100_4_1t10
private theorem n1100_3_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨738163,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_4_0j10 n1100_4_1j10
private theorem n1100_3_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨738163,1382400,by decide,by decide⟩ : ℚ) (⟨3419,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_3_1v (by simp) n1100_3_1t10
private theorem n1100_2_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨3419,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_3_0j10 n1100_3_1j10
private theorem n1100_2_1j5 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨3419,6400,by decide,by decide⟩ : ℚ) (⟨2887,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_2_1v (by simp) n1100_2_1t5
private theorem n1100_2_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨3419,6400,by decide,by decide⟩ : ℚ) (⟨2887,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_2_1v (by simp) n1100_2_1t10
private theorem n1100_1_0j5 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨2887,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1100_2_0j5 n1100_2_1j5
private theorem n1100_1_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨2887,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_2_0j10 n1100_2_1j10
private theorem n1100_1_1j5 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨2887,5400,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_1_1v (by simp) n1100_1_1t5
private theorem n1100_1_1j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨2887,5400,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1100_1_1v (by simp) n1100_1_1t10
private theorem n1100_0_0j5 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1100_1_0j5 n1100_1_1j5
private theorem n1100_0_0j10 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1100_1_0j10 n1100_1_1j10
private theorem n1100_0_0j4 : SpanFeatureComponent (atomOwner ⟨1100,by decide⟩) 106 (⟨1441,2700,by decide,by decide⟩ : ℚ) (⟨107,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion113.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1100_valid endpointValue1101_valid endpointPass1100_4
theorem atomReplay1100 : Numerics.SpanFeatureBounds (atomOwner ⟨1100,by decide⟩) (atomSpan ⟨1100,by decide⟩) (atomLeft ⟨1100,by decide⟩) (atomRight ⟨1100,by decide⟩) := by
  have hs : atomSpan ⟨1100,by decide⟩ = 106 := by decide +kernel
  have hl : atomLeft ⟨1100,by decide⟩ = (⟨1441,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1100,by decide⟩ = (⟨107,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1100_0_0j0
  · exact n1100_0_0j1
  · exact n1100_0_0j2
  · exact n1100_0_0j3
  · exact n1100_0_0j4
  · exact n1100_0_0j5
  · exact n1100_0_0j6
  · exact n1100_0_0j7
  · exact n1100_0_0j8
  · exact n1100_0_0j9
  · exact n1100_0_0j10
private theorem n1101_0_0j0 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t0
private theorem n1101_0_0j1 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t1
private theorem n1101_0_0j2 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t2
private theorem n1101_0_0j3 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t3
private theorem n1101_0_0j5 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t5
private theorem n1101_0_0j6 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes107) n1101_0_0v (fun _ => activeSpan107) n1101_0_0t6
private theorem n1101_0_0j7 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t7
private theorem n1101_0_0j8 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t8
private theorem n1101_0_0j9 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_0_0v (by simp) n1101_0_0t9
private theorem n1101_1_0j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨2891,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_1_0v (by simp) n1101_1_0t10
private theorem n1101_2_2j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨2891,5400,by decide,by decide⟩ : ℚ) (⟨3429,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_2_2v (by simp) n1101_2_2t10
private theorem n1101_3_6j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨3429,6400,by decide,by decide⟩ : ℚ) (⟨148201,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_3_6v (by simp) n1101_3_6t10
private theorem n1101_4_14j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨148201,276480,by decide,by decide⟩ : ℚ) (⟨219611,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_4_14v (by simp) n1101_4_14t10
private theorem n1101_5_30j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨219611,409600,by decide,by decide⟩ : ℚ) (⟨47441969,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_5_30v (by simp) n1101_5_30t10
private theorem n1101_6_62j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨47441969,88473600,by decide,by decide⟩ : ℚ) (⟨14057779,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_6_62v (by simp) n1101_6_62t10
private theorem n1101_7_126j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨14057779,26214400,by decide,by decide⟩ : ℚ) (⟨607315597,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_7_126v (by simp) n1101_7_126t10
private theorem n1101_8_254j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨607315597,1132462080,by decide,by decide⟩ : ℚ) (⟨899741331,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_8_254v (by simp) n1101_8_254t10
private theorem n1101_8_255j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨899741331,1677721600,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1101_8_255v (by simp) n1101_8_255t10
private theorem n1101_7_127j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨607315597,1132462080,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_8_254j10 n1101_8_255j10
private theorem n1101_6_63j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨14057779,26214400,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_7_126j10 n1101_7_127j10
private theorem n1101_5_31j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨47441969,88473600,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_6_62j10 n1101_6_63j10
private theorem n1101_4_15j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨219611,409600,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_5_30j10 n1101_5_31j10
private theorem n1101_3_7j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨148201,276480,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_4_14j10 n1101_4_15j10
private theorem n1101_2_3j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨3429,6400,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_3_6j10 n1101_3_7j10
private theorem n1101_1_1j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨2891,5400,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_2_2j10 n1101_2_3j10
private theorem n1101_0_0j10 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1101_1_0j10 n1101_1_1j10
private theorem n1101_0_0j4 : SpanFeatureComponent (atomOwner ⟨1101,by decide⟩) 107 (⟨107,200,by decide,by decide⟩ : ℚ) (⟨362,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion114.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1101_valid endpointValue1102_valid endpointPass1101_4
theorem atomReplay1101 : Numerics.SpanFeatureBounds (atomOwner ⟨1101,by decide⟩) (atomSpan ⟨1101,by decide⟩) (atomLeft ⟨1101,by decide⟩) (atomRight ⟨1101,by decide⟩) := by
  have hs : atomSpan ⟨1101,by decide⟩ = 107 := by decide +kernel
  have hl : atomLeft ⟨1101,by decide⟩ = (⟨107,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1101,by decide⟩ = (⟨362,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1101_0_0j0
  · exact n1101_0_0j1
  · exact n1101_0_0j2
  · exact n1101_0_0j3
  · exact n1101_0_0j4
  · exact n1101_0_0j5
  · exact n1101_0_0j6
  · exact n1101_0_0j7
  · exact n1101_0_0j8
  · exact n1101_0_0j9
  · exact n1101_0_0j10
private theorem n1102_0_0j0 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t0
private theorem n1102_0_0j1 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t1
private theorem n1102_0_0j2 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t2
private theorem n1102_0_0j3 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t3
private theorem n1102_0_0j6 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes107) n1102_0_0v (fun _ => activeSpan107) n1102_0_0t6
private theorem n1102_0_0j7 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t7
private theorem n1102_0_0j8 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t8
private theorem n1102_0_0j9 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_0_0v (by simp) n1102_0_0t9
private theorem n1102_2_0j5 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨92773,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_2_0v (by simp) n1102_2_0t5
private theorem n1102_8_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨24293802367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_8_0v (by simp) n1102_8_0t10
private theorem n1102_8_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨24293802367,45298483200,by decide,by decide⟩ : ℚ) (⟨112473133,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_8_1v (by simp) n1102_8_1t10
private theorem n1102_7_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨112473133,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_8_0j10 n1102_8_1j10
private theorem n1102_7_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨112473133,209715200,by decide,by decide⟩ : ℚ) (⟨379609183,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_7_1v (by simp) n1102_7_1t10
private theorem n1102_6_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨379609183,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_7_0j10 n1102_7_1j10
private theorem n1102_6_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨379609183,707788800,by decide,by decide⟩ : ℚ) (⟨351513,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_6_1v (by simp) n1102_6_1t10
private theorem n1102_5_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨351513,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_6_0j10 n1102_6_1j10
private theorem n1102_5_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨351513,655360,by decide,by decide⟩ : ℚ) (⟨5932567,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_5_1v (by simp) n1102_5_1t10
private theorem n1102_4_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨5932567,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_5_0j10 n1102_5_1j10
private theorem n1102_4_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨5932567,11059200,by decide,by decide⟩ : ℚ) (⟨27473,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_4_1v (by simp) n1102_4_1t10
private theorem n1102_3_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨27473,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_4_0j10 n1102_4_1j10
private theorem n1102_3_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨27473,51200,by decide,by decide⟩ : ℚ) (⟨92773,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_3_1v (by simp) n1102_3_1t10
private theorem n1102_2_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨92773,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_3_0j10 n1102_3_1j10
private theorem n1102_2_1j5 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨92773,172800,by decide,by decide⟩ : ℚ) (⟨43,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_2_1v (by simp) n1102_2_1t5
private theorem n1102_2_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨92773,172800,by decide,by decide⟩ : ℚ) (⟨43,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_2_1v (by simp) n1102_2_1t10
private theorem n1102_1_0j5 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨43,80,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1102_2_0j5 n1102_2_1j5
private theorem n1102_1_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨43,80,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_2_0j10 n1102_2_1j10
private theorem n1102_1_1j5 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨43,80,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_1_1v (by simp) n1102_1_1t5
private theorem n1102_2_2j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨43,80,by decide,by decide⟩ : ℚ) (⟨92987,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_2_2v (by simp) n1102_2_2t10
private theorem n1102_3_6j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨92987,172800,by decide,by decide⟩ : ℚ) (⟨27567,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_3_6v (by simp) n1102_3_6t10
private theorem n1102_4_14j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨27567,51200,by decide,by decide⟩ : ℚ) (⟨5956073,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_4_14v (by simp) n1102_4_14t10
private theorem n1102_5_30j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨5956073,11059200,by decide,by decide⟩ : ℚ) (⟨352999,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_5_30v (by simp) n1102_5_30t10
private theorem n1102_6_62j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨352999,655360,by decide,by decide⟩ : ℚ) (⟨381263777,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_6_62v (by simp) n1102_6_62t10
private theorem n1102_7_126j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨381263777,707788800,by decide,by decide⟩ : ℚ) (⟨112970707,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_7_126v (by simp) n1102_7_126t10
private theorem n1102_8_254j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨112970707,209715200,by decide,by decide⟩ : ℚ) (⟨24402067073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_8_254v (by simp) n1102_8_254t10
private theorem n1102_8_255j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨24402067073,45298483200,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1102_8_255v (by simp) n1102_8_255t10
private theorem n1102_7_127j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨112970707,209715200,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_8_254j10 n1102_8_255j10
private theorem n1102_6_63j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨381263777,707788800,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_7_126j10 n1102_7_127j10
private theorem n1102_5_31j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨352999,655360,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_6_62j10 n1102_6_63j10
private theorem n1102_4_15j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨5956073,11059200,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_5_30j10 n1102_5_31j10
private theorem n1102_3_7j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨27567,51200,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_4_14j10 n1102_4_15j10
private theorem n1102_2_3j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨92987,172800,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_3_6j10 n1102_3_7j10
private theorem n1102_1_1j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨43,80,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_2_2j10 n1102_2_3j10
private theorem n1102_0_0j5 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1102_1_0j5 n1102_1_1j5
private theorem n1102_0_0j10 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1102_1_0j10 n1102_1_1j10
private theorem n1102_0_0j4 : SpanFeatureComponent (atomOwner ⟨1102,by decide⟩) 107 (⟨362,675,by decide,by decide⟩ : ℚ) (⟨2909,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion114.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1102_valid endpointValue1103_valid endpointPass1102_4
theorem atomReplay1102 : Numerics.SpanFeatureBounds (atomOwner ⟨1102,by decide⟩) (atomSpan ⟨1102,by decide⟩) (atomLeft ⟨1102,by decide⟩) (atomRight ⟨1102,by decide⟩) := by
  have hs : atomSpan ⟨1102,by decide⟩ = 107 := by decide +kernel
  have hl : atomLeft ⟨1102,by decide⟩ = (⟨362,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1102,by decide⟩ = (⟨2909,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1102_0_0j0
  · exact n1102_0_0j1
  · exact n1102_0_0j2
  · exact n1102_0_0j3
  · exact n1102_0_0j4
  · exact n1102_0_0j5
  · exact n1102_0_0j6
  · exact n1102_0_0j7
  · exact n1102_0_0j8
  · exact n1102_0_0j9
  · exact n1102_0_0j10
private theorem n1103_0_0j0 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t0
private theorem n1103_0_0j1 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t1
private theorem n1103_0_0j2 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t2
private theorem n1103_0_0j3 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t3
private theorem n1103_0_0j6 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes107) n1103_0_0v (fun _ => activeSpan107) n1103_0_0t6
private theorem n1103_0_0j7 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t7
private theorem n1103_0_0j8 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t8
private theorem n1103_0_0j9 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_0_0v (by simp) n1103_0_0t9
private theorem n1103_1_0j5 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨1457,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_1_0v (by simp) n1103_1_0t5
private theorem n1103_8_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨903809389,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_8_0v (by simp) n1103_8_0t10
private theorem n1103_8_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨903809389,1677721600,by decide,by decide⟩ : ℚ) (⟨610081139,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_8_1v (by simp) n1103_8_1t10
private theorem n1103_7_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨610081139,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_8_0j10 n1103_8_1j10
private theorem n1103_7_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨610081139,1132462080,by decide,by decide⟩ : ℚ) (⟨14122701,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_7_1v (by simp) n1103_7_1t10
private theorem n1103_6_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨14122701,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_7_0j10 n1103_7_1j10
private theorem n1103_6_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨14122701,26214400,by decide,by decide⟩ : ℚ) (⟨47667151,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_6_1v (by simp) n1103_6_1t10
private theorem n1103_5_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨47667151,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_6_0j10 n1103_6_1j10
private theorem n1103_5_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨47667151,88473600,by decide,by decide⟩ : ℚ) (⟨220709,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_5_1v (by simp) n1103_5_1t10
private theorem n1103_4_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨220709,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_5_0j10 n1103_5_1j10
private theorem n1103_4_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨220709,409600,by decide,by decide⟩ : ℚ) (⟨29803,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_4_1v (by simp) n1103_4_1t10
private theorem n1103_3_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨29803,55296,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_4_0j10 n1103_4_1j10
private theorem n1103_3_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨29803,55296,by decide,by decide⟩ : ℚ) (⟨3451,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_3_1v (by simp) n1103_3_1t10
private theorem n1103_2_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨3451,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_3_0j10 n1103_3_1j10
private theorem n1103_2_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨3451,6400,by decide,by decide⟩ : ℚ) (⟨1457,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_2_1v (by simp) n1103_2_1t10
private theorem n1103_1_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨1457,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_2_0j10 n1103_2_1j10
private theorem n1103_1_1j5 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨1457,2700,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_1_1v (by simp) n1103_1_1t5
private theorem n1103_2_2j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨1457,2700,by decide,by decide⟩ : ℚ) (⟨18659,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_2_2v (by simp) n1103_2_2t10
private theorem n1103_3_6j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨18659,34560,by decide,by decide⟩ : ℚ) (⟨746461,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_3_6v (by simp) n1103_3_6t10
private theorem n1103_4_14j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨746461,1382400,by decide,by decide⟩ : ℚ) (⟨5971897,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_4_14v (by simp) n1103_4_14t10
private theorem n1103_5_30j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨5971897,11059200,by decide,by decide⟩ : ℚ) (⟨47775601,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_5_30v (by simp) n1103_5_30t10
private theorem n1103_6_62j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨47775601,88473600,by decide,by decide⟩ : ℚ) (⟨76441133,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_6_62v (by simp) n1103_6_62t10
private theorem n1103_6_63j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨76441133,141557760,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1103_6_63v (by simp) n1103_6_63t10
private theorem n1103_5_31j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨47775601,88473600,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_6_62j10 n1103_6_63j10
private theorem n1103_4_15j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨5971897,11059200,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_5_30j10 n1103_5_31j10
private theorem n1103_3_7j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨746461,1382400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_4_14j10 n1103_4_15j10
private theorem n1103_2_3j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨18659,34560,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_3_6j10 n1103_3_7j10
private theorem n1103_1_1j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨1457,2700,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_2_2j10 n1103_2_3j10
private theorem n1103_0_0j5 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1103_1_0j5 n1103_1_1j5
private theorem n1103_0_0j10 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1103_1_0j10 n1103_1_1j10
private theorem n1103_0_0j4 : SpanFeatureComponent (atomOwner ⟨1103,by decide⟩) 107 (⟨2909,5400,by decide,by decide⟩ : ℚ) (⟨27,50,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion114.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1103_valid endpointValue1104_valid endpointPass1103_4
theorem atomReplay1103 : Numerics.SpanFeatureBounds (atomOwner ⟨1103,by decide⟩) (atomSpan ⟨1103,by decide⟩) (atomLeft ⟨1103,by decide⟩) (atomRight ⟨1103,by decide⟩) := by
  have hs : atomSpan ⟨1103,by decide⟩ = 107 := by decide +kernel
  have hl : atomLeft ⟨1103,by decide⟩ = (⟨2909,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1103,by decide⟩ = (⟨27,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1103_0_0j0
  · exact n1103_0_0j1
  · exact n1103_0_0j2
  · exact n1103_0_0j3
  · exact n1103_0_0j4
  · exact n1103_0_0j5
  · exact n1103_0_0j6
  · exact n1103_0_0j7
  · exact n1103_0_0j8
  · exact n1103_0_0j9
  · exact n1103_0_0j10
private theorem n1104_0_0j0 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t0
private theorem n1104_0_0j1 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t1
private theorem n1104_0_0j2 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t2
private theorem n1104_0_0j3 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t3
private theorem n1104_0_0j6 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes108) n1104_0_0v (fun _ => activeSpan108) n1104_0_0t6
private theorem n1104_0_0j7 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t7
private theorem n1104_0_0j8 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t8
private theorem n1104_0_0j9 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_0_0v (by simp) n1104_0_0t9
private theorem n1104_1_0j5 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨1459,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_1_0v (by simp) n1104_1_0t5
private theorem n1104_5_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨47775887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_5_0v (by simp) n1104_5_0t10
private theorem n1104_5_1j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨47775887,88473600,by decide,by decide⟩ : ℚ) (⟨5972039,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_5_1v (by simp) n1104_5_1t10
private theorem n1104_4_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨5972039,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_5_0j10 n1104_5_1j10
private theorem n1104_4_1j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨5972039,11059200,by decide,by decide⟩ : ℚ) (⟨746531,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_4_1v (by simp) n1104_4_1t10
private theorem n1104_3_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨746531,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_4_0j10 n1104_4_1j10
private theorem n1104_3_1j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨746531,1382400,by decide,by decide⟩ : ℚ) (⟨93329,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_3_1v (by simp) n1104_3_1t10
private theorem n1104_2_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨93329,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_3_0j10 n1104_3_1j10
private theorem n1104_2_1j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨93329,172800,by decide,by decide⟩ : ℚ) (⟨1459,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_2_1v (by simp) n1104_2_1t10
private theorem n1104_1_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨1459,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_2_0j10 n1104_2_1j10
private theorem n1104_1_1j5 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨1459,2700,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_1_1v (by simp) n1104_1_1t5
private theorem n1104_2_2j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨1459,2700,by decide,by decide⟩ : ℚ) (⟨3461,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_2_2v (by simp) n1104_2_2t10
private theorem n1104_3_6j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨3461,6400,by decide,by decide⟩ : ℚ) (⟨747917,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_3_6v (by simp) n1104_3_6t10
private theorem n1104_4_14j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨747917,1382400,by decide,by decide⟩ : ℚ) (⟨221659,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_4_14v (by simp) n1104_4_14t10
private theorem n1104_5_30j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨221659,409600,by decide,by decide⟩ : ℚ) (⟨47884337,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_5_30v (by simp) n1104_5_30t10
private theorem n1104_6_62j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨47884337,88473600,by decide,by decide⟩ : ℚ) (⟨14188851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_6_62v (by simp) n1104_6_62t10
private theorem n1104_7_126j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨14188851,26214400,by decide,by decide⟩ : ℚ) (⟨3064889537,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_7_126v (by simp) n1104_7_126t10
private theorem n1104_8_254j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨3064889537,5662310400,by decide,by decide⟩ : ℚ) (⟨908129939,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_8_254v (by simp) n1104_8_254t10
private theorem n1104_8_255j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨908129939,1677721600,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1104_8_255v (by simp) n1104_8_255t10
private theorem n1104_7_127j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨3064889537,5662310400,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_8_254j10 n1104_8_255j10
private theorem n1104_6_63j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨14188851,26214400,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_7_126j10 n1104_7_127j10
private theorem n1104_5_31j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨47884337,88473600,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_6_62j10 n1104_6_63j10
private theorem n1104_4_15j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨221659,409600,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_5_30j10 n1104_5_31j10
private theorem n1104_3_7j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨747917,1382400,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_4_14j10 n1104_4_15j10
private theorem n1104_2_3j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨3461,6400,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_3_6j10 n1104_3_7j10
private theorem n1104_1_1j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨1459,2700,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_2_2j10 n1104_2_3j10
private theorem n1104_0_0j5 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1104_1_0j5 n1104_1_1j5
private theorem n1104_0_0j10 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1104_1_0j10 n1104_1_1j10
private theorem n1104_0_0j4 : SpanFeatureComponent (atomOwner ⟨1104,by decide⟩) 108 (⟨27,50,by decide,by decide⟩ : ℚ) (⟨2923,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion115.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1104_valid endpointValue1105_valid endpointPass1104_4
theorem atomReplay1104 : Numerics.SpanFeatureBounds (atomOwner ⟨1104,by decide⟩) (atomSpan ⟨1104,by decide⟩) (atomLeft ⟨1104,by decide⟩) (atomRight ⟨1104,by decide⟩) := by
  have hs : atomSpan ⟨1104,by decide⟩ = 108 := by decide +kernel
  have hl : atomLeft ⟨1104,by decide⟩ = (⟨27,50,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1104,by decide⟩ = (⟨2923,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1104_0_0j0
  · exact n1104_0_0j1
  · exact n1104_0_0j2
  · exact n1104_0_0j3
  · exact n1104_0_0j4
  · exact n1104_0_0j5
  · exact n1104_0_0j6
  · exact n1104_0_0j7
  · exact n1104_0_0j8
  · exact n1104_0_0j9
  · exact n1104_0_0j10
private theorem n1105_0_0j0 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t0
private theorem n1105_0_0j1 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t1
private theorem n1105_0_0j2 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t2
private theorem n1105_0_0j3 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t3
private theorem n1105_0_0j6 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes108) n1105_0_0v (fun _ => activeSpan108) n1105_0_0t6
private theorem n1105_0_0j7 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t7
private theorem n1105_0_0j8 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t8
private theorem n1105_0_0j9 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_0_0v (by simp) n1105_0_0t9
private theorem n1105_2_0j5 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨93637,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_2_0v (by simp) n1105_2_0t5
private theorem n1105_8_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨24520294783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_8_0v (by simp) n1105_8_0t10
private theorem n1105_8_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨24520294783,45298483200,by decide,by decide⟩ : ℚ) (⟨113521709,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_8_1v (by simp) n1105_8_1t10
private theorem n1105_7_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨113521709,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_8_0j10 n1105_8_1j10
private theorem n1105_7_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨113521709,209715200,by decide,by decide⟩ : ℚ) (⟨383148127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_7_1v (by simp) n1105_7_1t10
private theorem n1105_6_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨383148127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_7_0j10 n1105_7_1j10
private theorem n1105_6_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨383148127,707788800,by decide,by decide⟩ : ℚ) (⟨1773949,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_6_1v (by simp) n1105_6_1t10
private theorem n1105_5_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨1773949,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_6_0j10 n1105_6_1j10
private theorem n1105_5_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨1773949,3276800,by decide,by decide⟩ : ℚ) (⟨5987863,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_5_1v (by simp) n1105_5_1t10
private theorem n1105_4_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨5987863,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_5_0j10 n1105_5_1j10
private theorem n1105_4_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨5987863,11059200,by decide,by decide⟩ : ℚ) (⟨27729,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_4_1v (by simp) n1105_4_1t10
private theorem n1105_3_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨27729,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_4_0j10 n1105_4_1j10
private theorem n1105_3_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨27729,51200,by decide,by decide⟩ : ℚ) (⟨93637,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_3_1v (by simp) n1105_3_1t10
private theorem n1105_2_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨93637,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_3_0j10 n1105_3_1j10
private theorem n1105_2_1j5 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨93637,172800,by decide,by decide⟩ : ℚ) (⟨217,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_2_1v (by simp) n1105_2_1t5
private theorem n1105_2_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨93637,172800,by decide,by decide⟩ : ℚ) (⟨217,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_2_1v (by simp) n1105_2_1t10
private theorem n1105_1_0j5 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨217,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1105_2_0j5 n1105_2_1j5
private theorem n1105_1_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨217,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_2_0j10 n1105_2_1j10
private theorem n1105_1_1j5 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨217,400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_1_1v (by simp) n1105_1_1t5
private theorem n1105_2_2j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨217,400,by decide,by decide⟩ : ℚ) (⟨93851,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_2_2v (by simp) n1105_2_2t10
private theorem n1105_3_6j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨93851,172800,by decide,by decide⟩ : ℚ) (⟨27823,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_3_6v (by simp) n1105_3_6t10
private theorem n1105_4_14j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨27823,51200,by decide,by decide⟩ : ℚ) (⟨6011369,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_4_14v (by simp) n1105_4_14t10
private theorem n1105_5_30j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨6011369,11059200,by decide,by decide⟩ : ℚ) (⟨1781379,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_5_30v (by simp) n1105_5_30t10
private theorem n1105_6_62j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨1781379,3276800,by decide,by decide⟩ : ℚ) (⟨384802721,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_6_62v (by simp) n1105_6_62t10
private theorem n1105_7_126j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨384802721,707788800,by decide,by decide⟩ : ℚ) (⟨114019283,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_7_126v (by simp) n1105_7_126t10
private theorem n1105_8_254j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨114019283,209715200,by decide,by decide⟩ : ℚ) (⟨24628559489,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_8_254v (by simp) n1105_8_254t10
private theorem n1105_8_255j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨24628559489,45298483200,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1105_8_255v (by simp) n1105_8_255t10
private theorem n1105_7_127j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨114019283,209715200,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_8_254j10 n1105_8_255j10
private theorem n1105_6_63j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨384802721,707788800,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_7_126j10 n1105_7_127j10
private theorem n1105_5_31j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨1781379,3276800,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_6_62j10 n1105_6_63j10
private theorem n1105_4_15j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨6011369,11059200,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_5_30j10 n1105_5_31j10
private theorem n1105_3_7j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨27823,51200,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_4_14j10 n1105_4_15j10
private theorem n1105_2_3j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨93851,172800,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_3_6j10 n1105_3_7j10
private theorem n1105_1_1j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨217,400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_2_2j10 n1105_2_3j10
private theorem n1105_0_0j5 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1105_1_0j5 n1105_1_1j5
private theorem n1105_0_0j10 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1105_1_0j10 n1105_1_1j10
private theorem n1105_0_0j4 : SpanFeatureComponent (atomOwner ⟨1105,by decide⟩) 108 (⟨2923,5400,by decide,by decide⟩ : ℚ) (⟨367,675,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion115.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1105_valid endpointValue1106_valid endpointPass1105_4
theorem atomReplay1105 : Numerics.SpanFeatureBounds (atomOwner ⟨1105,by decide⟩) (atomSpan ⟨1105,by decide⟩) (atomLeft ⟨1105,by decide⟩) (atomRight ⟨1105,by decide⟩) := by
  have hs : atomSpan ⟨1105,by decide⟩ = 108 := by decide +kernel
  have hl : atomLeft ⟨1105,by decide⟩ = (⟨2923,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1105,by decide⟩ = (⟨367,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1105_0_0j0
  · exact n1105_0_0j1
  · exact n1105_0_0j2
  · exact n1105_0_0j3
  · exact n1105_0_0j4
  · exact n1105_0_0j5
  · exact n1105_0_0j6
  · exact n1105_0_0j7
  · exact n1105_0_0j8
  · exact n1105_0_0j9
  · exact n1105_0_0j10
private theorem n1106_0_0j0 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t0
private theorem n1106_0_0j1 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t1
private theorem n1106_0_0j2 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t2
private theorem n1106_0_0j3 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t3
private theorem n1106_0_0j6 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes108) n1106_0_0v (fun _ => activeSpan108) n1106_0_0t6
private theorem n1106_0_0j7 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t7
private theorem n1106_0_0j8 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t8
private theorem n1106_0_0j9 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_0_0v (by simp) n1106_0_0t9
private theorem n1106_2_0j5 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨3483,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_2_0v (by simp) n1106_2_0t5
private theorem n1106_8_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨912197997,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_8_0v (by simp) n1106_8_0t10
private theorem n1106_8_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨912197997,1677721600,by decide,by decide⟩ : ℚ) (⟨3078717247,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_8_1v (by simp) n1106_8_1t10
private theorem n1106_7_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨3078717247,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_8_0j10 n1106_8_1j10
private theorem n1106_7_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨3078717247,5662310400,by decide,by decide⟩ : ℚ) (⟨14253773,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_7_1v (by simp) n1106_7_1t10
private theorem n1106_6_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨14253773,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_7_0j10 n1106_7_1j10
private theorem n1106_6_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨14253773,26214400,by decide,by decide⟩ : ℚ) (⟨48109519,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_6_1v (by simp) n1106_6_1t10
private theorem n1106_5_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨48109519,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_6_0j10 n1106_6_1j10
private theorem n1106_5_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨48109519,88473600,by decide,by decide⟩ : ℚ) (⟨222757,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_5_1v (by simp) n1106_5_1t10
private theorem n1106_4_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨222757,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_5_0j10 n1106_5_1j10
private theorem n1106_4_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨222757,409600,by decide,by decide⟩ : ℚ) (⟨751987,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_4_1v (by simp) n1106_4_1t10
private theorem n1106_3_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨751987,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_4_0j10 n1106_4_1j10
private theorem n1106_3_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨751987,1382400,by decide,by decide⟩ : ℚ) (⟨3483,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_3_1v (by simp) n1106_3_1t10
private theorem n1106_2_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨3483,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_3_0j10 n1106_3_1j10
private theorem n1106_2_1j5 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨3483,6400,by decide,by decide⟩ : ℚ) (⟨2941,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_2_1v (by simp) n1106_2_1t5
private theorem n1106_2_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨3483,6400,by decide,by decide⟩ : ℚ) (⟨2941,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_2_1v (by simp) n1106_2_1t10
private theorem n1106_1_0j5 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨2941,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1106_2_0j5 n1106_2_1j5
private theorem n1106_1_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨2941,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_2_0j10 n1106_2_1j10
private theorem n1106_1_1j5 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨2941,5400,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_1_1v (by simp) n1106_1_1t5
private theorem n1106_2_2j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨2941,5400,by decide,by decide⟩ : ℚ) (⟨94159,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_2_2v (by simp) n1106_2_2t10
private theorem n1106_3_6j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨94159,172800,by decide,by decide⟩ : ℚ) (⟨753373,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_3_6v (by simp) n1106_3_6t10
private theorem n1106_4_14j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨753373,1382400,by decide,by decide⟩ : ℚ) (⟨6027193,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_4_14v (by simp) n1106_4_14t10
private theorem n1106_5_30j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨6027193,11059200,by decide,by decide⟩ : ℚ) (⟨48217969,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_5_30v (by simp) n1106_5_30t10
private theorem n1106_5_31j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨48217969,88473600,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1106_5_31v (by simp) n1106_5_31t10
private theorem n1106_4_15j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨6027193,11059200,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_5_30j10 n1106_5_31j10
private theorem n1106_3_7j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨753373,1382400,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_4_14j10 n1106_4_15j10
private theorem n1106_2_3j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨94159,172800,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_3_6j10 n1106_3_7j10
private theorem n1106_1_1j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨2941,5400,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_2_2j10 n1106_2_3j10
private theorem n1106_0_0j5 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1106_1_0j5 n1106_1_1j5
private theorem n1106_0_0j10 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1106_1_0j10 n1106_1_1j10
private theorem n1106_0_0j4 : SpanFeatureComponent (atomOwner ⟨1106,by decide⟩) 108 (⟨367,675,by decide,by decide⟩ : ℚ) (⟨109,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion115.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1106_valid endpointValue1107_valid endpointPass1106_4
theorem atomReplay1106 : Numerics.SpanFeatureBounds (atomOwner ⟨1106,by decide⟩) (atomSpan ⟨1106,by decide⟩) (atomLeft ⟨1106,by decide⟩) (atomRight ⟨1106,by decide⟩) := by
  have hs : atomSpan ⟨1106,by decide⟩ = 108 := by decide +kernel
  have hl : atomLeft ⟨1106,by decide⟩ = (⟨367,675,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1106,by decide⟩ = (⟨109,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1106_0_0j0
  · exact n1106_0_0j1
  · exact n1106_0_0j2
  · exact n1106_0_0j3
  · exact n1106_0_0j4
  · exact n1106_0_0j5
  · exact n1106_0_0j6
  · exact n1106_0_0j7
  · exact n1106_0_0j8
  · exact n1106_0_0j9
  · exact n1106_0_0j10
private theorem n1107_0_0j0 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t0
private theorem n1107_0_0j1 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t1
private theorem n1107_0_0j2 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t2
private theorem n1107_0_0j3 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t3
private theorem n1107_0_0j6 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes109) n1107_0_0v (fun _ => activeSpan109) n1107_0_0t6
private theorem n1107_0_0j7 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t7
private theorem n1107_0_0j8 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t8
private theorem n1107_0_0j9 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_0_0v (by simp) n1107_0_0t9
private theorem n1107_1_0j5 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨589,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_1_0v (by simp) n1107_1_0t5
private theorem n1107_5_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨9643651,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_5_0v (by simp) n1107_5_0t10
private theorem n1107_5_1j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨9643651,17694720,by decide,by decide⟩ : ℚ) (⟨1205467,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_5_1v (by simp) n1107_5_1t10
private theorem n1107_4_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨1205467,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_5_0j10 n1107_5_1j10
private theorem n1107_4_1j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨1205467,2211840,by decide,by decide⟩ : ℚ) (⟨753443,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_4_1v (by simp) n1107_4_1t10
private theorem n1107_3_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨753443,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_4_0j10 n1107_4_1j10
private theorem n1107_3_1j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨753443,1382400,by decide,by decide⟩ : ℚ) (⟨94193,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_3_1v (by simp) n1107_3_1t10
private theorem n1107_2_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨94193,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_3_0j10 n1107_3_1j10
private theorem n1107_2_1j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨94193,172800,by decide,by decide⟩ : ℚ) (⟨589,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_2_1v (by simp) n1107_2_1t10
private theorem n1107_1_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨589,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_2_0j10 n1107_2_1j10
private theorem n1107_1_1j5 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨589,1080,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_1_1v (by simp) n1107_1_1t5
private theorem n1107_2_2j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨589,1080,by decide,by decide⟩ : ℚ) (⟨3493,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_2_2v (by simp) n1107_2_2t10
private theorem n1107_3_6j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨3493,6400,by decide,by decide⟩ : ℚ) (⟨754829,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_3_6v (by simp) n1107_3_6t10
private theorem n1107_4_14j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨754829,1382400,by decide,by decide⟩ : ℚ) (⟨223707,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_4_14v (by simp) n1107_4_14t10
private theorem n1107_5_30j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨223707,409600,by decide,by decide⟩ : ℚ) (⟨9665341,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_5_30v (by simp) n1107_5_30t10
private theorem n1107_6_62j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨9665341,17694720,by decide,by decide⟩ : ℚ) (⟨14319923,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_6_62v (by simp) n1107_6_62t10
private theorem n1107_7_126j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨14319923,26214400,by decide,by decide⟩ : ℚ) (⟨3093201089,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_7_126v (by simp) n1107_7_126t10
private theorem n1107_8_254j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨3093201089,5662310400,by decide,by decide⟩ : ℚ) (⟨916518547,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_8_254v (by simp) n1107_8_254t10
private theorem n1107_8_255j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨916518547,1677721600,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1107_8_255v (by simp) n1107_8_255t10
private theorem n1107_7_127j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨3093201089,5662310400,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_8_254j10 n1107_8_255j10
private theorem n1107_6_63j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨14319923,26214400,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_7_126j10 n1107_7_127j10
private theorem n1107_5_31j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨9665341,17694720,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_6_62j10 n1107_6_63j10
private theorem n1107_4_15j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨223707,409600,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_5_30j10 n1107_5_31j10
private theorem n1107_3_7j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨754829,1382400,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_4_14j10 n1107_4_15j10
private theorem n1107_2_3j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨3493,6400,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_3_6j10 n1107_3_7j10
private theorem n1107_1_1j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨589,1080,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_2_2j10 n1107_2_3j10
private theorem n1107_0_0j5 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1107_1_0j5 n1107_1_1j5
private theorem n1107_0_0j10 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1107_1_0j10 n1107_1_1j10
private theorem n1107_0_0j4 : SpanFeatureComponent (atomOwner ⟨1107,by decide⟩) 109 (⟨109,200,by decide,by decide⟩ : ℚ) (⟨59,108,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion116.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1107_valid endpointValue1108_valid endpointPass1107_4
theorem atomReplay1107 : Numerics.SpanFeatureBounds (atomOwner ⟨1107,by decide⟩) (atomSpan ⟨1107,by decide⟩) (atomLeft ⟨1107,by decide⟩) (atomRight ⟨1107,by decide⟩) := by
  have hs : atomSpan ⟨1107,by decide⟩ = 109 := by decide +kernel
  have hl : atomLeft ⟨1107,by decide⟩ = (⟨109,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1107,by decide⟩ = (⟨59,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1107_0_0j0
  · exact n1107_0_0j1
  · exact n1107_0_0j2
  · exact n1107_0_0j3
  · exact n1107_0_0j4
  · exact n1107_0_0j5
  · exact n1107_0_0j6
  · exact n1107_0_0j7
  · exact n1107_0_0j8
  · exact n1107_0_0j9
  · exact n1107_0_0j10
private theorem n1108_0_0j0 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t0
private theorem n1108_0_0j1 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t1
private theorem n1108_0_0j2 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t2
private theorem n1108_0_0j3 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t3
private theorem n1108_0_0j6 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes109) n1108_0_0v (fun _ => activeSpan109) n1108_0_0t6
private theorem n1108_0_0j7 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t7
private theorem n1108_0_0j8 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t8
private theorem n1108_0_0j9 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_0_0v (by simp) n1108_0_0t9
private theorem n1108_1_0j5 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨94501,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_1_0v (by simp) n1108_1_0t5
private theorem n1108_7_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨24746787199,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_7_0v (by simp) n1108_7_0t10
private theorem n1108_7_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨24746787199,45298483200,by decide,by decide⟩ : ℚ) (⟨22914057,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_7_1v (by simp) n1108_7_1t10
private theorem n1108_6_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨22914057,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_7_0j10 n1108_7_1j10
private theorem n1108_6_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨22914057,41943040,by decide,by decide⟩ : ℚ) (⟨386687071,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_6_1v (by simp) n1108_6_1t10
private theorem n1108_5_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨386687071,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_6_0j10 n1108_6_1j10
private theorem n1108_5_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨386687071,707788800,by decide,by decide⟩ : ℚ) (⟨1790333,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_5_1v (by simp) n1108_5_1t10
private theorem n1108_4_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨1790333,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_5_0j10 n1108_5_1j10
private theorem n1108_4_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨1790333,3276800,by decide,by decide⟩ : ℚ) (⟨6043159,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_4_1v (by simp) n1108_4_1t10
private theorem n1108_3_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨6043159,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_4_0j10 n1108_4_1j10
private theorem n1108_3_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨6043159,11059200,by decide,by decide⟩ : ℚ) (⟨5597,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_3_1v (by simp) n1108_3_1t10
private theorem n1108_2_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨5597,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_3_0j10 n1108_3_1j10
private theorem n1108_2_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨5597,10240,by decide,by decide⟩ : ℚ) (⟨94501,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_2_1v (by simp) n1108_2_1t10
private theorem n1108_1_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨94501,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_2_0j10 n1108_2_1j10
private theorem n1108_1_1j5 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨94501,172800,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_1_1v (by simp) n1108_1_1t5
private theorem n1108_2_2j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨94501,172800,by decide,by decide⟩ : ℚ) (⟨756433,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_2_2v (by simp) n1108_2_2t10
private theorem n1108_3_6j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨756433,1382400,by decide,by decide⟩ : ℚ) (⟨1210637,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_3_6v (by simp) n1108_3_6t10
private theorem n1108_4_14j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨1210637,2211840,by decide,by decide⟩ : ℚ) (⟨9686477,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_4_14v (by simp) n1108_4_14t10
private theorem n1108_5_30j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨9686477,17694720,by decide,by decide⟩ : ℚ) (⟨387486721,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_5_30v (by simp) n1108_5_30t10
private theorem n1108_6_62j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨387486721,707788800,by decide,by decide⟩ : ℚ) (⟨3100004353,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_6_62v (by simp) n1108_6_62t10
private theorem n1108_7_126j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨3100004353,5662310400,by decide,by decide⟩ : ℚ) (⟨4960095437,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_7_126v (by simp) n1108_7_126t10
private theorem n1108_7_127j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨4960095437,9059696640,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1108_7_127v (by simp) n1108_7_127t10
private theorem n1108_6_63j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨3100004353,5662310400,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_7_126j10 n1108_7_127j10
private theorem n1108_5_31j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨387486721,707788800,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_6_62j10 n1108_6_63j10
private theorem n1108_4_15j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨9686477,17694720,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_5_30j10 n1108_5_31j10
private theorem n1108_3_7j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨1210637,2211840,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_4_14j10 n1108_4_15j10
private theorem n1108_2_3j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨756433,1382400,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_3_6j10 n1108_3_7j10
private theorem n1108_1_1j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨94501,172800,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_2_2j10 n1108_2_3j10
private theorem n1108_0_0j5 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1108_1_0j5 n1108_1_1j5
private theorem n1108_0_0j10 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1108_1_0j10 n1108_1_1j10
private theorem n1108_0_0j4 : SpanFeatureComponent (atomOwner ⟨1108,by decide⟩) 109 (⟨59,108,by decide,by decide⟩ : ℚ) (⟨219,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion116.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1108_valid endpointValue1109_valid endpointPass1108_4
theorem atomReplay1108 : Numerics.SpanFeatureBounds (atomOwner ⟨1108,by decide⟩) (atomSpan ⟨1108,by decide⟩) (atomLeft ⟨1108,by decide⟩) (atomRight ⟨1108,by decide⟩) := by
  have hs : atomSpan ⟨1108,by decide⟩ = 109 := by decide +kernel
  have hl : atomLeft ⟨1108,by decide⟩ = (⟨59,108,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1108,by decide⟩ = (⟨219,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1108_0_0j0
  · exact n1108_0_0j1
  · exact n1108_0_0j2
  · exact n1108_0_0j3
  · exact n1108_0_0j4
  · exact n1108_0_0j5
  · exact n1108_0_0j6
  · exact n1108_0_0j7
  · exact n1108_0_0j8
  · exact n1108_0_0j9
  · exact n1108_0_0j10
private theorem n1109_0_0j0 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t0
private theorem n1109_0_0j1 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t1
private theorem n1109_0_0j2 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t2
private theorem n1109_0_0j3 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t3
private theorem n1109_0_0j6 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes109) n1109_0_0v (fun _ => activeSpan109) n1109_0_0t6
private theorem n1109_0_0j7 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t7
private theorem n1109_0_0j8 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t8
private theorem n1109_0_0j9 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_0_0v (by simp) n1109_0_0t9
private theorem n1109_1_0j5 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨18943,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_1_0v (by simp) n1109_1_0t5
private theorem n1109_7_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨24801361919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_7_0v (by simp) n1109_7_0t10
private theorem n1109_7_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨24801361919,45298483200,by decide,by decide⟩ : ℚ) (⟨620045107,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_7_1v (by simp) n1109_7_1t10
private theorem n1109_6_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨620045107,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_7_0j10 n1109_7_1j10
private theorem n1109_6_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨620045107,1132462080,by decide,by decide⟩ : ℚ) (⟨77508403,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_6_1v (by simp) n1109_6_1t10
private theorem n1109_5_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨77508403,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_6_0j10 n1109_6_1j10
private theorem n1109_5_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨77508403,141557760,by decide,by decide⟩ : ℚ) (⟨48446207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_5_1v (by simp) n1109_5_1t10
private theorem n1109_4_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨48446207,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_5_0j10 n1109_5_1j10
private theorem n1109_4_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨48446207,88473600,by decide,by decide⟩ : ℚ) (⟨6056639,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_4_1v (by simp) n1109_4_1t10
private theorem n1109_3_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨6056639,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_4_0j10 n1109_4_1j10
private theorem n1109_3_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨6056639,11059200,by decide,by decide⟩ : ℚ) (⟨151459,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_3_1v (by simp) n1109_3_1t10
private theorem n1109_2_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨151459,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_3_0j10 n1109_3_1j10
private theorem n1109_2_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨151459,276480,by decide,by decide⟩ : ℚ) (⟨18943,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_2_1v (by simp) n1109_2_1t10
private theorem n1109_1_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨18943,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_2_0j10 n1109_2_1j10
private theorem n1109_1_1j5 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨18943,34560,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_1_1v (by simp) n1109_1_1t5
private theorem n1109_2_2j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨18943,34560,by decide,by decide⟩ : ℚ) (⟨28079,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_2_2v (by simp) n1109_2_2t10
private theorem n1109_3_6j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨28079,51200,by decide,by decide⟩ : ℚ) (⟨1213333,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_3_6v (by simp) n1109_3_6t10
private theorem n1109_4_14j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨1213333,2211840,by decide,by decide⟩ : ℚ) (⟨1797763,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_4_14v (by simp) n1109_4_14t10
private theorem n1109_5_30j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨1797763,3276800,by decide,by decide⟩ : ℚ) (⟨77668333,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_5_30v (by simp) n1109_5_30t10
private theorem n1109_6_62j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨77668333,141557760,by decide,by decide⟩ : ℚ) (⟨115067859,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_6_62v (by simp) n1109_6_62t10
private theorem n1109_7_126j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨115067859,209715200,by decide,by decide⟩ : ℚ) (⟨4971010381,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_7_126v (by simp) n1109_7_126t10
private theorem n1109_7_127j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨4971010381,9059696640,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1109_7_127v (by simp) n1109_7_127t10
private theorem n1109_6_63j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨115067859,209715200,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_7_126j10 n1109_7_127j10
private theorem n1109_5_31j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨77668333,141557760,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_6_62j10 n1109_6_63j10
private theorem n1109_4_15j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨1797763,3276800,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_5_30j10 n1109_5_31j10
private theorem n1109_3_7j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨1213333,2211840,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_4_14j10 n1109_4_15j10
private theorem n1109_2_3j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨28079,51200,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_3_6j10 n1109_3_7j10
private theorem n1109_1_1j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨18943,34560,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_2_2j10 n1109_2_3j10
private theorem n1109_0_0j5 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1109_1_0j5 n1109_1_1j5
private theorem n1109_0_0j10 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1109_1_0j10 n1109_1_1j10
private theorem n1109_0_0j4 : SpanFeatureComponent (atomOwner ⟨1109,by decide⟩) 109 (⟨219,400,by decide,by decide⟩ : ℚ) (⟨2963,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion116.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1109_valid endpointValue1110_valid endpointPass1109_4
theorem atomReplay1109 : Numerics.SpanFeatureBounds (atomOwner ⟨1109,by decide⟩) (atomSpan ⟨1109,by decide⟩) (atomLeft ⟨1109,by decide⟩) (atomRight ⟨1109,by decide⟩) := by
  have hs : atomSpan ⟨1109,by decide⟩ = 109 := by decide +kernel
  have hl : atomLeft ⟨1109,by decide⟩ = (⟨219,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1109,by decide⟩ = (⟨2963,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1109_0_0j0
  · exact n1109_0_0j1
  · exact n1109_0_0j2
  · exact n1109_0_0j3
  · exact n1109_0_0j4
  · exact n1109_0_0j5
  · exact n1109_0_0j6
  · exact n1109_0_0j7
  · exact n1109_0_0j8
  · exact n1109_0_0j9
  · exact n1109_0_0j10
private theorem n1110_0_0j0 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t0
private theorem n1110_0_0j1 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t1
private theorem n1110_0_0j2 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t2
private theorem n1110_0_0j3 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t3
private theorem n1110_0_0j6 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes109) n1110_0_0v (fun _ => activeSpan109) n1110_0_0t6
private theorem n1110_0_0j7 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t7
private theorem n1110_0_0j8 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t8
private theorem n1110_0_0j9 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_0_0v (by simp) n1110_0_0t9
private theorem n1110_3_0j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨758899,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_3_0v (by simp) n1110_3_0t5
private theorem n1110_8_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨184117321,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_8_0v (by simp) n1110_8_0t10
private theorem n1110_8_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨184117321,335544320,by decide,by decide⟩ : ℚ) (⟨3107028799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_8_1v (by simp) n1110_8_1t10
private theorem n1110_7_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨3107028799,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_8_0j10 n1110_8_1j10
private theorem n1110_7_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨3107028799,5662310400,by decide,by decide⟩ : ℚ) (⟨2876969,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_7_1v (by simp) n1110_7_1t10
private theorem n1110_6_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨2876969,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_7_0j10 n1110_7_1j10
private theorem n1110_6_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2876969,5242880,by decide,by decide⟩ : ℚ) (⟨48551887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_6_1v (by simp) n1110_6_1t10
private theorem n1110_5_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨48551887,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_6_0j10 n1110_6_1j10
private theorem n1110_5_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨48551887,88473600,by decide,by decide⟩ : ℚ) (⟨44961,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_5_1v (by simp) n1110_5_1t10
private theorem n1110_4_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨44961,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_5_0j10 n1110_5_1j10
private theorem n1110_4_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨44961,81920,by decide,by decide⟩ : ℚ) (⟨758899,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_4_1v (by simp) n1110_4_1t10
private theorem n1110_3_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨758899,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_4_0j10 n1110_4_1j10
private theorem n1110_3_1j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨758899,1382400,by decide,by decide⟩ : ℚ) (⟨703,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_3_1v (by simp) n1110_3_1t5
private theorem n1110_3_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨758899,1382400,by decide,by decide⟩ : ℚ) (⟨703,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_3_1v (by simp) n1110_3_1t10
private theorem n1110_2_0j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨703,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1110_3_0j5 n1110_3_1j5
private theorem n1110_2_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨703,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_3_0j10 n1110_3_1j10
private theorem n1110_2_1j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨703,1280,by decide,by decide⟩ : ℚ) (⟨371,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_2_1v (by simp) n1110_2_1t5
private theorem n1110_2_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨703,1280,by decide,by decide⟩ : ℚ) (⟨371,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_2_1v (by simp) n1110_2_1t10
private theorem n1110_1_0j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨371,675,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1110_2_0j5 n1110_2_1j5
private theorem n1110_1_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨371,675,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_2_0j10 n1110_2_1j10
private theorem n1110_1_1j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨371,675,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_1_1v (by simp) n1110_1_1t5
private theorem n1110_2_2j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨371,675,by decide,by decide⟩ : ℚ) (⟨95023,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_2_2v (by simp) n1110_2_2t10
private theorem n1110_3_6j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨95023,172800,by decide,by decide⟩ : ℚ) (⟨152057,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_3_6v (by simp) n1110_3_6t10
private theorem n1110_4_14j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨152057,276480,by decide,by decide⟩ : ℚ) (⟨6082489,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_4_14v (by simp) n1110_4_14t10
private theorem n1110_5_30j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨6082489,11059200,by decide,by decide⟩ : ℚ) (⟨48660337,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_5_30v (by simp) n1110_5_30t10
private theorem n1110_5_31j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨48660337,88473600,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1110_5_31v (by simp) n1110_5_31t10
private theorem n1110_4_15j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨6082489,11059200,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_5_30j10 n1110_5_31j10
private theorem n1110_3_7j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨152057,276480,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_4_14j10 n1110_4_15j10
private theorem n1110_2_3j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨95023,172800,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_3_6j10 n1110_3_7j10
private theorem n1110_1_1j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨371,675,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_2_2j10 n1110_2_3j10
private theorem n1110_0_0j5 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1110_1_0j5 n1110_1_1j5
private theorem n1110_0_0j10 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1110_1_0j10 n1110_1_1j10
private theorem n1110_0_0j4 : SpanFeatureComponent (atomOwner ⟨1110,by decide⟩) 109 (⟨2963,5400,by decide,by decide⟩ : ℚ) (⟨11,20,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion116.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1110_valid endpointValue1111_valid endpointPass1110_4
theorem atomReplay1110 : Numerics.SpanFeatureBounds (atomOwner ⟨1110,by decide⟩) (atomSpan ⟨1110,by decide⟩) (atomLeft ⟨1110,by decide⟩) (atomRight ⟨1110,by decide⟩) := by
  have hs : atomSpan ⟨1110,by decide⟩ = 109 := by decide +kernel
  have hl : atomLeft ⟨1110,by decide⟩ = (⟨2963,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1110,by decide⟩ = (⟨11,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1110_0_0j0
  · exact n1110_0_0j1
  · exact n1110_0_0j2
  · exact n1110_0_0j3
  · exact n1110_0_0j4
  · exact n1110_0_0j5
  · exact n1110_0_0j6
  · exact n1110_0_0j7
  · exact n1110_0_0j8
  · exact n1110_0_0j9
  · exact n1110_0_0j10
private theorem n1111_0_0j0 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t0
private theorem n1111_0_0j1 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t1
private theorem n1111_0_0j2 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t2
private theorem n1111_0_0j3 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t3
private theorem n1111_0_0j6 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes110) n1111_0_0v (fun _ => activeSpan110) n1111_0_0t6
private theorem n1111_0_0j7 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t7
private theorem n1111_0_0j8 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t8
private theorem n1111_0_0j9 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_0_0v (by simp) n1111_0_0t9
private theorem n1111_1_0j5 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨743,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_1_0v (by simp) n1111_1_0t5
private theorem n1111_7_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨622854259,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_7_0v (by simp) n1111_7_0t10
private theorem n1111_7_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨622854259,1132462080,by decide,by decide⟩ : ℚ) (⟨389284127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_7_1v (by simp) n1111_7_1t10
private theorem n1111_6_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨389284127,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_7_0j10 n1111_7_1j10
private theorem n1111_6_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨389284127,707788800,by decide,by decide⟩ : ℚ) (⟨48660623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_6_1v (by simp) n1111_6_1t10
private theorem n1111_5_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨48660623,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_6_0j10 n1111_6_1j10
private theorem n1111_5_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨48660623,88473600,by decide,by decide⟩ : ℚ) (⟨6082631,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_5_1v (by simp) n1111_5_1t10
private theorem n1111_4_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨6082631,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_5_0j10 n1111_5_1j10
private theorem n1111_4_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨6082631,11059200,by decide,by decide⟩ : ℚ) (⟨152071,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_4_1v (by simp) n1111_4_1t10
private theorem n1111_3_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨152071,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_4_0j10 n1111_4_1j10
private theorem n1111_3_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨152071,276480,by decide,by decide⟩ : ℚ) (⟨95057,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_3_1v (by simp) n1111_3_1t10
private theorem n1111_2_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨95057,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_3_0j10 n1111_3_1j10
private theorem n1111_2_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨95057,172800,by decide,by decide⟩ : ℚ) (⟨743,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_2_1v (by simp) n1111_2_1t10
private theorem n1111_1_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨743,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_2_0j10 n1111_2_1j10
private theorem n1111_1_1j5 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨743,1350,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_1_1v (by simp) n1111_1_1t5
private theorem n1111_2_2j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨743,1350,by decide,by decide⟩ : ℚ) (⟨141,256,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_2_2v (by simp) n1111_2_2t10
private theorem n1111_3_6j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨141,256,by decide,by decide⟩ : ℚ) (⟨761741,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_3_6v (by simp) n1111_3_6t10
private theorem n1111_4_14j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨761741,1382400,by decide,by decide⟩ : ℚ) (⟨45151,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_4_14v (by simp) n1111_4_14t10
private theorem n1111_5_30j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨45151,81920,by decide,by decide⟩ : ℚ) (⟨48769073,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_5_30v (by simp) n1111_5_30t10
private theorem n1111_6_62j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨48769073,88473600,by decide,by decide⟩ : ℚ) (⟨2890199,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_6_62v (by simp) n1111_6_62t10
private theorem n1111_7_126j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨2890199,5242880,by decide,by decide⟩ : ℚ) (⟨3121512641,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_7_126v (by simp) n1111_7_126t10
private theorem n1111_8_254j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨3121512641,5662310400,by decide,by decide⟩ : ℚ) (⟨184981431,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_8_254v (by simp) n1111_8_254t10
private theorem n1111_8_255j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨184981431,335544320,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1111_8_255v (by simp) n1111_8_255t10
private theorem n1111_7_127j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨3121512641,5662310400,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_8_254j10 n1111_8_255j10
private theorem n1111_6_63j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨2890199,5242880,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_7_126j10 n1111_7_127j10
private theorem n1111_5_31j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨48769073,88473600,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_6_62j10 n1111_6_63j10
private theorem n1111_4_15j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨45151,81920,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_5_30j10 n1111_5_31j10
private theorem n1111_3_7j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨761741,1382400,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_4_14j10 n1111_4_15j10
private theorem n1111_2_3j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨141,256,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_3_6j10 n1111_3_7j10
private theorem n1111_1_1j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨743,1350,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_2_2j10 n1111_2_3j10
private theorem n1111_0_0j5 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1111_1_0j5 n1111_1_1j5
private theorem n1111_0_0j10 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1111_1_0j10 n1111_1_1j10
private theorem n1111_0_0j4 : SpanFeatureComponent (atomOwner ⟨1111,by decide⟩) 110 (⟨11,20,by decide,by decide⟩ : ℚ) (⟨2977,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion117.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1111_valid endpointValue1112_valid endpointPass1111_4
theorem atomReplay1111 : Numerics.SpanFeatureBounds (atomOwner ⟨1111,by decide⟩) (atomSpan ⟨1111,by decide⟩) (atomLeft ⟨1111,by decide⟩) (atomRight ⟨1111,by decide⟩) := by
  have hs : atomSpan ⟨1111,by decide⟩ = 110 := by decide +kernel
  have hl : atomLeft ⟨1111,by decide⟩ = (⟨11,20,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1111,by decide⟩ = (⟨2977,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1111_0_0j0
  · exact n1111_0_0j1
  · exact n1111_0_0j2
  · exact n1111_0_0j3
  · exact n1111_0_0j4
  · exact n1111_0_0j5
  · exact n1111_0_0j6
  · exact n1111_0_0j7
  · exact n1111_0_0j8
  · exact n1111_0_0j9
  · exact n1111_0_0j10
private theorem n1112_0_0j0 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t0
private theorem n1112_0_0j1 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t1
private theorem n1112_0_0j2 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t2
private theorem n1112_0_0j3 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t3
private theorem n1112_0_0j6 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes110) n1112_0_0v (fun _ => activeSpan110) n1112_0_0t6
private theorem n1112_0_0j7 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t7
private theorem n1112_0_0j8 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t8
private theorem n1112_0_0j9 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_0_0v (by simp) n1112_0_0t9
private theorem n1112_2_0j5 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨28241,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_2_0v (by simp) n1112_2_0t5
private theorem n1112_7_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨4994655923,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_7_0v (by simp) n1112_7_0t10
private theorem n1112_7_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨4994655923,9059696640,by decide,by decide⟩ : ℚ) (⟨115618861,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_7_1v (by simp) n1112_7_1t10
private theorem n1112_6_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨115618861,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_7_0j10 n1112_7_1j10
private theorem n1112_6_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨115618861,209715200,by decide,by decide⟩ : ℚ) (⟨78045203,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_6_1v (by simp) n1112_6_1t10
private theorem n1112_5_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨78045203,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_6_0j10 n1112_6_1j10
private theorem n1112_5_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨78045203,141557760,by decide,by decide⟩ : ℚ) (⟨1806717,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_5_1v (by simp) n1112_5_1t10
private theorem n1112_4_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨1806717,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_5_0j10 n1112_5_1j10
private theorem n1112_4_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨1806717,3276800,by decide,by decide⟩ : ℚ) (⟨1219691,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_4_1v (by simp) n1112_4_1t10
private theorem n1112_3_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨1219691,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_4_0j10 n1112_4_1j10
private theorem n1112_3_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨1219691,2211840,by decide,by decide⟩ : ℚ) (⟨28241,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_3_1v (by simp) n1112_3_1t10
private theorem n1112_2_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨28241,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_3_0j10 n1112_3_1j10
private theorem n1112_2_1j5 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨28241,51200,by decide,by decide⟩ : ℚ) (⟨19073,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_2_1v (by simp) n1112_2_1t5
private theorem n1112_2_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨28241,51200,by decide,by decide⟩ : ℚ) (⟨19073,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_2_1v (by simp) n1112_2_1t10
private theorem n1112_1_0j5 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨19073,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1112_2_0j5 n1112_2_1j5
private theorem n1112_1_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨19073,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_2_0j10 n1112_2_1j10
private theorem n1112_1_1j5 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨19073,34560,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_1_1v (by simp) n1112_1_1t5
private theorem n1112_2_2j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨19073,34560,by decide,by decide⟩ : ℚ) (⟨152669,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_2_2v (by simp) n1112_2_2t10
private theorem n1112_3_6j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨152669,276480,by decide,by decide⟩ : ℚ) (⟨6108481,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_3_6v (by simp) n1112_3_6t10
private theorem n1112_4_14j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨6108481,11059200,by decide,by decide⟩ : ℚ) (⟨48874753,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_4_14v (by simp) n1112_4_14t10
private theorem n1112_5_30j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨48874753,88473600,by decide,by decide⟩ : ℚ) (⟨78205133,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_5_30v (by simp) n1112_5_30t10
private theorem n1112_6_62j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨78205133,141557760,by decide,by decide⟩ : ℚ) (⟨625663181,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_6_62v (by simp) n1112_6_62t10
private theorem n1112_7_126j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨625663181,1132462080,by decide,by decide⟩ : ℚ) (⟨25026969601,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_7_126v (by simp) n1112_7_126t10
private theorem n1112_7_127j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨25026969601,45298483200,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1112_7_127v (by simp) n1112_7_127t10
private theorem n1112_6_63j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨625663181,1132462080,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_7_126j10 n1112_7_127j10
private theorem n1112_5_31j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨78205133,141557760,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_6_62j10 n1112_6_63j10
private theorem n1112_4_15j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨48874753,88473600,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_5_30j10 n1112_5_31j10
private theorem n1112_3_7j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨6108481,11059200,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_4_14j10 n1112_4_15j10
private theorem n1112_2_3j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨152669,276480,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_3_6j10 n1112_3_7j10
private theorem n1112_1_1j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨19073,34560,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_2_2j10 n1112_2_3j10
private theorem n1112_0_0j5 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1112_1_0j5 n1112_1_1j5
private theorem n1112_0_0j10 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1112_1_0j10 n1112_1_1j10
private theorem n1112_0_0j4 : SpanFeatureComponent (atomOwner ⟨1112,by decide⟩) 110 (⟨2977,5400,by decide,by decide⟩ : ℚ) (⟨221,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion117.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1112_valid endpointValue1113_valid endpointPass1112_4
theorem atomReplay1112 : Numerics.SpanFeatureBounds (atomOwner ⟨1112,by decide⟩) (atomSpan ⟨1112,by decide⟩) (atomLeft ⟨1112,by decide⟩) (atomRight ⟨1112,by decide⟩) := by
  have hs : atomSpan ⟨1112,by decide⟩ = 110 := by decide +kernel
  have hl : atomLeft ⟨1112,by decide⟩ = (⟨2977,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1112,by decide⟩ = (⟨221,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1112_0_0j0
  · exact n1112_0_0j1
  · exact n1112_0_0j2
  · exact n1112_0_0j3
  · exact n1112_0_0j4
  · exact n1112_0_0j5
  · exact n1112_0_0j6
  · exact n1112_0_0j7
  · exact n1112_0_0j8
  · exact n1112_0_0j9
  · exact n1112_0_0j10
private theorem n1113_0_0j0 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t0
private theorem n1113_0_0j1 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t1
private theorem n1113_0_0j2 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t2
private theorem n1113_0_0j3 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t3
private theorem n1113_0_0j6 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes110) n1113_0_0v (fun _ => activeSpan110) n1113_0_0t6
private theorem n1113_0_0j7 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t7
private theorem n1113_0_0j8 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t8
private theorem n1113_0_0j9 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_0_0v (by simp) n1113_0_0t9
private theorem n1113_2_0j5 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨764207,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_2_0v (by simp) n1113_2_0t5
private theorem n1113_7_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨5005570867,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_7_0v (by simp) n1113_7_0t10
private theorem n1113_7_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨5005570867,9059696640,by decide,by decide⟩ : ℚ) (⟨3128537087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_7_1v (by simp) n1113_7_1t10
private theorem n1113_6_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨3128537087,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_7_0j10 n1113_7_1j10
private theorem n1113_6_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨3128537087,5662310400,by decide,by decide⟩ : ℚ) (⟨391080959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_6_1v (by simp) n1113_6_1t10
private theorem n1113_5_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨391080959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_6_0j10 n1113_6_1j10
private theorem n1113_5_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨391080959,707788800,by decide,by decide⟩ : ℚ) (⟨1955543,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_5_1v (by simp) n1113_5_1t10
private theorem n1113_4_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨1955543,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_5_0j10 n1113_5_1j10
private theorem n1113_4_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨1955543,3538944,by decide,by decide⟩ : ℚ) (⟨1222387,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_4_1v (by simp) n1113_4_1t10
private theorem n1113_3_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨1222387,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_4_0j10 n1113_4_1j10
private theorem n1113_3_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨1222387,2211840,by decide,by decide⟩ : ℚ) (⟨764207,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_3_1v (by simp) n1113_3_1t10
private theorem n1113_2_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨764207,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_3_0j10 n1113_3_1j10
private theorem n1113_2_1j5 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨764207,1382400,by decide,by decide⟩ : ℚ) (⟨95579,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_2_1v (by simp) n1113_2_1t5
private theorem n1113_2_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨764207,1382400,by decide,by decide⟩ : ℚ) (⟨95579,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_2_1v (by simp) n1113_2_1t10
private theorem n1113_1_0j5 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨95579,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1113_2_0j5 n1113_2_1j5
private theorem n1113_1_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨95579,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_2_0j10 n1113_2_1j10
private theorem n1113_1_1j5 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨95579,172800,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_1_1v (by simp) n1113_1_1t5
private theorem n1113_2_2j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨95579,172800,by decide,by decide⟩ : ℚ) (⟨5667,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_2_2v (by simp) n1113_2_2t10
private theorem n1113_3_6j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨5667,10240,by decide,by decide⟩ : ℚ) (⟨6121961,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_3_6v (by simp) n1113_3_6t10
private theorem n1113_4_14j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨6121961,11059200,by decide,by decide⟩ : ℚ) (⟨1814147,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_4_14v (by simp) n1113_4_14t10
private theorem n1113_5_30j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨1814147,3276800,by decide,by decide⟩ : ℚ) (⟨391880609,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_5_30v (by simp) n1113_5_30t10
private theorem n1113_6_62j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨391880609,707788800,by decide,by decide⟩ : ℚ) (⟨23223287,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_6_62v (by simp) n1113_6_62t10
private theorem n1113_7_126j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨23223287,41943040,by decide,by decide⟩ : ℚ) (⟨25081544321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_7_126v (by simp) n1113_7_126t10
private theorem n1113_7_127j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨25081544321,45298483200,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1113_7_127v (by simp) n1113_7_127t10
private theorem n1113_6_63j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨23223287,41943040,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_7_126j10 n1113_7_127j10
private theorem n1113_5_31j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨391880609,707788800,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_6_62j10 n1113_6_63j10
private theorem n1113_4_15j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨1814147,3276800,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_5_30j10 n1113_5_31j10
private theorem n1113_3_7j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨6121961,11059200,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_4_14j10 n1113_4_15j10
private theorem n1113_2_3j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨5667,10240,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_3_6j10 n1113_3_7j10
private theorem n1113_1_1j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨95579,172800,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_2_2j10 n1113_2_3j10
private theorem n1113_0_0j5 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1113_1_0j5 n1113_1_1j5
private theorem n1113_0_0j10 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1113_1_0j10 n1113_1_1j10
private theorem n1113_0_0j4 : SpanFeatureComponent (atomOwner ⟨1113,by decide⟩) 110 (⟨221,400,by decide,by decide⟩ : ℚ) (⟨299,540,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion117.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1113_valid endpointValue1114_valid endpointPass1113_4
theorem atomReplay1113 : Numerics.SpanFeatureBounds (atomOwner ⟨1113,by decide⟩) (atomSpan ⟨1113,by decide⟩) (atomLeft ⟨1113,by decide⟩) (atomRight ⟨1113,by decide⟩) := by
  have hs : atomSpan ⟨1113,by decide⟩ = 110 := by decide +kernel
  have hl : atomLeft ⟨1113,by decide⟩ = (⟨221,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1113,by decide⟩ = (⟨299,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1113_0_0j0
  · exact n1113_0_0j1
  · exact n1113_0_0j2
  · exact n1113_0_0j3
  · exact n1113_0_0j4
  · exact n1113_0_0j5
  · exact n1113_0_0j6
  · exact n1113_0_0j7
  · exact n1113_0_0j8
  · exact n1113_0_0j9
  · exact n1113_0_0j10
private theorem n1114_0_0j0 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t0
private theorem n1114_0_0j1 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t1
private theorem n1114_0_0j2 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t2
private theorem n1114_0_0j3 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t3
private theorem n1114_0_0j6 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes110) n1114_0_0v (fun _ => activeSpan110) n1114_0_0t6
private theorem n1114_0_0j7 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t7
private theorem n1114_0_0j8 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t8
private theorem n1114_0_0j9 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_0_0v (by simp) n1114_0_0t9
private theorem n1114_3_0j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨765811,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_3_0v (by simp) n1114_3_0t5
private theorem n1114_8_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨928975213,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_8_0v (by simp) n1114_8_0t10
private theorem n1114_8_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨928975213,1677721600,by decide,by decide⟩ : ℚ) (⟨3135340351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_8_1v (by simp) n1114_8_1t10
private theorem n1114_7_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨3135340351,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_8_0j10 n1114_8_1j10
private theorem n1114_7_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨3135340351,5662310400,by decide,by decide⟩ : ℚ) (⟨14515917,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_7_1v (by simp) n1114_7_1t10
private theorem n1114_6_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨14515917,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_7_0j10 n1114_7_1j10
private theorem n1114_6_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨14515917,26214400,by decide,by decide⟩ : ℚ) (⟨9798851,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_6_1v (by simp) n1114_6_1t10
private theorem n1114_5_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨9798851,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_6_0j10 n1114_6_1j10
private theorem n1114_5_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨9798851,17694720,by decide,by decide⟩ : ℚ) (⟨226853,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_5_1v (by simp) n1114_5_1t10
private theorem n1114_4_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨226853,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_5_0j10 n1114_5_1j10
private theorem n1114_4_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨226853,409600,by decide,by decide⟩ : ℚ) (⟨765811,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_4_1v (by simp) n1114_4_1t10
private theorem n1114_3_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨765811,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_4_0j10 n1114_4_1j10
private theorem n1114_3_1j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨765811,1382400,by decide,by decide⟩ : ℚ) (⟨3547,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_3_1v (by simp) n1114_3_1t5
private theorem n1114_3_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨765811,1382400,by decide,by decide⟩ : ℚ) (⟨3547,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_3_1v (by simp) n1114_3_1t10
private theorem n1114_2_0j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨3547,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1114_3_0j5 n1114_3_1j5
private theorem n1114_2_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨3547,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_3_0j10 n1114_3_1j10
private theorem n1114_2_1j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨3547,6400,by decide,by decide⟩ : ℚ) (⟨599,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_2_1v (by simp) n1114_2_1t5
private theorem n1114_2_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨3547,6400,by decide,by decide⟩ : ℚ) (⟨599,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_2_1v (by simp) n1114_2_1t10
private theorem n1114_1_0j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨599,1080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1114_2_0j5 n1114_2_1j5
private theorem n1114_1_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨599,1080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_2_0j10 n1114_2_1j10
private theorem n1114_1_1j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨599,1080,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_1_1v (by simp) n1114_1_1t5
private theorem n1114_2_2j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨599,1080,by decide,by decide⟩ : ℚ) (⟨95887,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_2_2v (by simp) n1114_2_2t10
private theorem n1114_3_6j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨95887,172800,by decide,by decide⟩ : ℚ) (⟨767197,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_3_6v (by simp) n1114_3_6t10
private theorem n1114_4_14j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨767197,1382400,by decide,by decide⟩ : ℚ) (⟨1227557,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_4_14v (by simp) n1114_4_14t10
private theorem n1114_5_30j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨1227557,2211840,by decide,by decide⟩ : ℚ) (⟨9820541,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_5_30v (by simp) n1114_5_30t10
private theorem n1114_5_31j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨9820541,17694720,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1114_5_31v (by simp) n1114_5_31t10
private theorem n1114_4_15j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨1227557,2211840,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_5_30j10 n1114_5_31j10
private theorem n1114_3_7j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨767197,1382400,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_4_14j10 n1114_4_15j10
private theorem n1114_2_3j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨95887,172800,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_3_6j10 n1114_3_7j10
private theorem n1114_1_1j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨599,1080,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_2_2j10 n1114_2_3j10
private theorem n1114_0_0j5 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1114_1_0j5 n1114_1_1j5
private theorem n1114_0_0j10 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1114_1_0j10 n1114_1_1j10
private theorem n1114_0_0j4 : SpanFeatureComponent (atomOwner ⟨1114,by decide⟩) 110 (⟨299,540,by decide,by decide⟩ : ℚ) (⟨111,200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion117.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1114_valid endpointValue1115_valid endpointPass1114_4
theorem atomReplay1114 : Numerics.SpanFeatureBounds (atomOwner ⟨1114,by decide⟩) (atomSpan ⟨1114,by decide⟩) (atomLeft ⟨1114,by decide⟩) (atomRight ⟨1114,by decide⟩) := by
  have hs : atomSpan ⟨1114,by decide⟩ = 110 := by decide +kernel
  have hl : atomLeft ⟨1114,by decide⟩ = (⟨299,540,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1114,by decide⟩ = (⟨111,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1114_0_0j0
  · exact n1114_0_0j1
  · exact n1114_0_0j2
  · exact n1114_0_0j3
  · exact n1114_0_0j4
  · exact n1114_0_0j5
  · exact n1114_0_0j6
  · exact n1114_0_0j7
  · exact n1114_0_0j8
  · exact n1114_0_0j9
  · exact n1114_0_0j10
private theorem n1115_0_0j0 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t0
private theorem n1115_0_0j1 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t1
private theorem n1115_0_0j2 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t2
private theorem n1115_0_0j3 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t3
private theorem n1115_0_0j6 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1115_0_0v (fun _ => activeSpan111) n1115_0_0t6
private theorem n1115_0_0j7 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t7
private theorem n1115_0_0j8 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t8
private theorem n1115_0_0j9 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_0_0v (by simp) n1115_0_0t9
private theorem n1115_3_0j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨767267,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_3_0v (by simp) n1115_3_0t5
private theorem n1115_6_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨392823071,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_6_0v (by simp) n1115_6_0t10
private theorem n1115_6_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨392823071,707788800,by decide,by decide⟩ : ℚ) (⟨49102991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_6_1v (by simp) n1115_6_1t10
private theorem n1115_5_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨49102991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_6_0j10 n1115_6_1j10
private theorem n1115_5_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨49102991,88473600,by decide,by decide⟩ : ℚ) (⟨6137927,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_5_1v (by simp) n1115_5_1t10
private theorem n1115_4_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨6137927,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_5_0j10 n1115_5_1j10
private theorem n1115_4_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨6137927,11059200,by decide,by decide⟩ : ℚ) (⟨767267,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_4_1v (by simp) n1115_4_1t10
private theorem n1115_3_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨767267,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_4_0j10 n1115_4_1j10
private theorem n1115_3_1j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨767267,1382400,by decide,by decide⟩ : ℚ) (⟨95921,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_3_1v (by simp) n1115_3_1t5
private theorem n1115_3_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨767267,1382400,by decide,by decide⟩ : ℚ) (⟨95921,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_3_1v (by simp) n1115_3_1t10
private theorem n1115_2_0j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨95921,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1115_3_0j5 n1115_3_1j5
private theorem n1115_2_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨95921,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_3_0j10 n1115_3_1j10
private theorem n1115_2_1j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨95921,172800,by decide,by decide⟩ : ℚ) (⟨2999,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_2_1v (by simp) n1115_2_1t5
private theorem n1115_2_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨95921,172800,by decide,by decide⟩ : ℚ) (⟨2999,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_2_1v (by simp) n1115_2_1t10
private theorem n1115_1_0j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨2999,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1115_2_0j5 n1115_2_1j5
private theorem n1115_1_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨2999,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_2_0j10 n1115_2_1j10
private theorem n1115_1_1j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨2999,5400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_1_1v (by simp) n1115_1_1t5
private theorem n1115_2_2j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨2999,5400,by decide,by decide⟩ : ℚ) (⟨3557,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_2_2v (by simp) n1115_2_2t10
private theorem n1115_3_6j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨3557,6400,by decide,by decide⟩ : ℚ) (⟨768653,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_3_6v (by simp) n1115_3_6t10
private theorem n1115_4_14j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨768653,1382400,by decide,by decide⟩ : ℚ) (⟨227803,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_4_14v (by simp) n1115_4_14t10
private theorem n1115_5_30j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨227803,409600,by decide,by decide⟩ : ℚ) (⟨49211441,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_5_30v (by simp) n1115_5_30t10
private theorem n1115_6_62j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨49211441,88473600,by decide,by decide⟩ : ℚ) (⟨14582067,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_6_62v (by simp) n1115_6_62t10
private theorem n1115_7_126j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨14582067,26214400,by decide,by decide⟩ : ℚ) (⟨3149824193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_7_126v (by simp) n1115_7_126t10
private theorem n1115_8_254j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨3149824193,5662310400,by decide,by decide⟩ : ℚ) (⟨933295763,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_8_254v (by simp) n1115_8_254t10
private theorem n1115_8_255j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨933295763,1677721600,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1115_8_255v (by simp) n1115_8_255t10
private theorem n1115_7_127j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨3149824193,5662310400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_8_254j10 n1115_8_255j10
private theorem n1115_6_63j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨14582067,26214400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_7_126j10 n1115_7_127j10
private theorem n1115_5_31j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨49211441,88473600,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_6_62j10 n1115_6_63j10
private theorem n1115_4_15j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨227803,409600,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_5_30j10 n1115_5_31j10
private theorem n1115_3_7j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨768653,1382400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_4_14j10 n1115_4_15j10
private theorem n1115_2_3j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨3557,6400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_3_6j10 n1115_3_7j10
private theorem n1115_1_1j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨2999,5400,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_2_2j10 n1115_2_3j10
private theorem n1115_0_0j5 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1115_1_0j5 n1115_1_1j5
private theorem n1115_0_0j10 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1115_1_0j10 n1115_1_1j10
private theorem n1115_0_0j4 : SpanFeatureComponent (atomOwner ⟨1115,by decide⟩) 111 (⟨111,200,by decide,by decide⟩ : ℚ) (⟨751,1350,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1115_valid endpointValue1116_valid endpointPass1115_4
theorem atomReplay1115 : Numerics.SpanFeatureBounds (atomOwner ⟨1115,by decide⟩) (atomSpan ⟨1115,by decide⟩) (atomLeft ⟨1115,by decide⟩) (atomRight ⟨1115,by decide⟩) := by
  have hs : atomSpan ⟨1115,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1115,by decide⟩ = (⟨111,200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1115,by decide⟩ = (⟨751,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1115_0_0j0
  · exact n1115_0_0j1
  · exact n1115_0_0j2
  · exact n1115_0_0j3
  · exact n1115_0_0j4
  · exact n1115_0_0j5
  · exact n1115_0_0j6
  · exact n1115_0_0j7
  · exact n1115_0_0j8
  · exact n1115_0_0j9
  · exact n1115_0_0j10
private theorem n1116_0_0j0 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t0
private theorem n1116_0_0j1 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t1
private theorem n1116_0_0j2 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t2
private theorem n1116_0_0j3 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t3
private theorem n1116_0_0j6 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1116_0_0v (fun _ => activeSpan111) n1116_0_0t6
private theorem n1116_0_0j7 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t7
private theorem n1116_0_0j8 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t8
private theorem n1116_0_0j9 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_0_0v (by simp) n1116_0_0t9
private theorem n1116_1_0j5 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨28497,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_1_0v (by simp) n1116_1_0t5
private theorem n1116_6_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨25199772031,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_6_0v (by simp) n1116_6_0t10
private theorem n1116_6_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨25199772031,45298483200,by decide,by decide⟩ : ℚ) (⟨116667437,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_6_1v (by simp) n1116_6_1t10
private theorem n1116_5_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨116667437,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_6_0j10 n1116_6_1j10
private theorem n1116_5_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨116667437,209715200,by decide,by decide⟩ : ℚ) (⟨393764959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_5_1v (by simp) n1116_5_1t10
private theorem n1116_4_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨393764959,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_5_0j10 n1116_5_1j10
private theorem n1116_4_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨393764959,707788800,by decide,by decide⟩ : ℚ) (⟨1823101,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_4_1v (by simp) n1116_4_1t10
private theorem n1116_3_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨1823101,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_4_0j10 n1116_4_1j10
private theorem n1116_3_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨1823101,3276800,by decide,by decide⟩ : ℚ) (⟨6153751,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_3_1v (by simp) n1116_3_1t10
private theorem n1116_2_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨6153751,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_3_0j10 n1116_3_1j10
private theorem n1116_2_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨6153751,11059200,by decide,by decide⟩ : ℚ) (⟨28497,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_2_1v (by simp) n1116_2_1t10
private theorem n1116_1_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨28497,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_2_0j10 n1116_2_1j10
private theorem n1116_1_1j5 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨28497,51200,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_1_1v (by simp) n1116_1_1t5
private theorem n1116_2_2j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨28497,51200,by decide,by decide⟩ : ℚ) (⟨6156989,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_2_2v (by simp) n1116_2_2t10
private theorem n1116_3_6j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨6156989,11059200,by decide,by decide⟩ : ℚ) (⟨1824539,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_3_6v (by simp) n1116_3_6t10
private theorem n1116_4_14j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨1824539,3276800,by decide,by decide⟩ : ℚ) (⟨394127153,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_4_14v (by simp) n1116_4_14t10
private theorem n1116_5_30j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨394127153,707788800,by decide,by decide⟩ : ℚ) (⟨116782387,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_5_30v (by simp) n1116_5_30t10
private theorem n1116_6_62j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨116782387,209715200,by decide,by decide⟩ : ℚ) (⟨25225425089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_6_62v (by simp) n1116_6_62t10
private theorem n1116_6_63j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨25225425089,45298483200,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1116_6_63v (by simp) n1116_6_63t10
private theorem n1116_5_31j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨116782387,209715200,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_6_62j10 n1116_6_63j10
private theorem n1116_4_15j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨394127153,707788800,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_5_30j10 n1116_5_31j10
private theorem n1116_3_7j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨1824539,3276800,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_4_14j10 n1116_4_15j10
private theorem n1116_2_3j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨6156989,11059200,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_3_6j10 n1116_3_7j10
private theorem n1116_1_1j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨28497,51200,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_2_2j10 n1116_2_3j10
private theorem n1116_0_0j5 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1116_1_0j5 n1116_1_1j5
private theorem n1116_0_0j10 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1116_1_0j10 n1116_1_1j10
private theorem n1116_0_0j4 : SpanFeatureComponent (atomOwner ⟨1116,by decide⟩) 111 (⟨751,1350,by decide,by decide⟩ : ℚ) (⟨96229,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1116_valid endpointValue1117_valid endpointPass1116_4
theorem atomReplay1116 : Numerics.SpanFeatureBounds (atomOwner ⟨1116,by decide⟩) (atomSpan ⟨1116,by decide⟩) (atomLeft ⟨1116,by decide⟩) (atomRight ⟨1116,by decide⟩) := by
  have hs : atomSpan ⟨1116,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1116,by decide⟩ = (⟨751,1350,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1116,by decide⟩ = (⟨96229,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1116_0_0j0
  · exact n1116_0_0j1
  · exact n1116_0_0j2
  · exact n1116_0_0j3
  · exact n1116_0_0j4
  · exact n1116_0_0j5
  · exact n1116_0_0j6
  · exact n1116_0_0j7
  · exact n1116_0_0j8
  · exact n1116_0_0j9
  · exact n1116_0_0j10
private theorem n1117_0_0j0 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t0
private theorem n1117_0_0j1 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t1
private theorem n1117_0_0j2 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t2
private theorem n1117_0_0j3 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t3
private theorem n1117_0_0j6 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1117_0_0v (fun _ => activeSpan111) n1117_0_0t6
private theorem n1117_0_0j7 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t7
private theorem n1117_0_0j8 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t8
private theorem n1117_0_0j9 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_0_0v (by simp) n1117_0_0t9
private theorem n1117_2_0j5 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨228161,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_2_0v (by simp) n1117_2_0t5
private theorem n1117_6_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨934306861,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_6_0v (by simp) n1117_6_0t10
private theorem n1117_6_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨934306861,1677721600,by decide,by decide⟩ : ℚ) (⟨3153339487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_6_1v (by simp) n1117_6_1t10
private theorem n1117_5_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨3153339487,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_6_0j10 n1117_6_1j10
private theorem n1117_5_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨3153339487,5662310400,by decide,by decide⟩ : ℚ) (⟨14599293,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_5_1v (by simp) n1117_5_1t10
private theorem n1117_4_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨14599293,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_5_0j10 n1117_5_1j10
private theorem n1117_4_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨14599293,26214400,by decide,by decide⟩ : ℚ) (⟨49275991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_4_1v (by simp) n1117_4_1t10
private theorem n1117_3_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨49275991,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_4_0j10 n1117_4_1j10
private theorem n1117_3_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨49275991,88473600,by decide,by decide⟩ : ℚ) (⟨228161,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_3_1v (by simp) n1117_3_1t10
private theorem n1117_2_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨228161,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_3_0j10 n1117_3_1j10
private theorem n1117_2_1j5 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨228161,409600,by decide,by decide⟩ : ℚ) (⟨770257,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_2_1v (by simp) n1117_2_1t5
private theorem n1117_2_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨228161,409600,by decide,by decide⟩ : ℚ) (⟨770257,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_2_1v (by simp) n1117_2_1t10
private theorem n1117_1_0j5 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨770257,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1117_2_0j5 n1117_2_1j5
private theorem n1117_1_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨770257,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_2_0j10 n1117_2_1j10
private theorem n1117_1_1j5 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨770257,1382400,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_1_1v (by simp) n1117_1_1t5
private theorem n1117_2_2j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨770257,1382400,by decide,by decide⟩ : ℚ) (⟨6163777,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_2_2v (by simp) n1117_2_2t10
private theorem n1117_3_6j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨6163777,11059200,by decide,by decide⟩ : ℚ) (⟨49317121,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_3_6v (by simp) n1117_3_6t10
private theorem n1117_4_14j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨49317121,88473600,by decide,by decide⟩ : ℚ) (⟨394564609,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_4_14v (by simp) n1117_4_14t10
private theorem n1117_5_30j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨394564609,707788800,by decide,by decide⟩ : ℚ) (⟨3156627457,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_5_30v (by simp) n1117_5_30t10
private theorem n1117_6_62j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨3156627457,5662310400,by decide,by decide⟩ : ℚ) (⟨25253462017,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_6_62v (by simp) n1117_6_62t10
private theorem n1117_6_63j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨25253462017,45298483200,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1117_6_63v (by simp) n1117_6_63t10
private theorem n1117_5_31j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨3156627457,5662310400,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_6_62j10 n1117_6_63j10
private theorem n1117_4_15j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨394564609,707788800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_5_30j10 n1117_5_31j10
private theorem n1117_3_7j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨49317121,88473600,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_4_14j10 n1117_4_15j10
private theorem n1117_2_3j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨6163777,11059200,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_3_6j10 n1117_3_7j10
private theorem n1117_1_1j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨770257,1382400,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_2_2j10 n1117_2_3j10
private theorem n1117_0_0j5 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1117_1_0j5 n1117_1_1j5
private theorem n1117_0_0j10 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1117_1_0j10 n1117_1_1j10
private theorem n1117_0_0j4 : SpanFeatureComponent (atomOwner ⟨1117,by decide⟩) 111 (⟨96229,172800,by decide,by decide⟩ : ℚ) (⟨223,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1117_valid endpointValue1118_valid endpointPass1117_4
theorem atomReplay1117 : Numerics.SpanFeatureBounds (atomOwner ⟨1117,by decide⟩) (atomSpan ⟨1117,by decide⟩) (atomLeft ⟨1117,by decide⟩) (atomRight ⟨1117,by decide⟩) := by
  have hs : atomSpan ⟨1117,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1117,by decide⟩ = (⟨96229,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1117,by decide⟩ = (⟨223,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1117_0_0j0
  · exact n1117_0_0j1
  · exact n1117_0_0j2
  · exact n1117_0_0j3
  · exact n1117_0_0j4
  · exact n1117_0_0j5
  · exact n1117_0_0j6
  · exact n1117_0_0j7
  · exact n1117_0_0j8
  · exact n1117_0_0j9
  · exact n1117_0_0j10
private theorem n1118_0_0j0 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t0
private theorem n1118_0_0j1 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t1
private theorem n1118_0_0j2 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t2
private theorem n1118_0_0j3 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t3
private theorem n1118_0_0j6 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1118_0_0v (fun _ => activeSpan111) n1118_0_0t6
private theorem n1118_0_0j7 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t7
private theorem n1118_0_0j8 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t8
private theorem n1118_0_0j9 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_0_0v (by simp) n1118_0_0t9
private theorem n1118_1_0j5 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨771119,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_1_0v (by simp) n1118_1_0t5
private theorem n1118_6_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨25254346751,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_6_0v (by simp) n1118_6_0t10
private theorem n1118_6_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨25254346751,45298483200,by decide,by decide⟩ : ℚ) (⟨3156848639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_6_1v (by simp) n1118_6_1t10
private theorem n1118_5_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨3156848639,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_6_0j10 n1118_6_1j10
private theorem n1118_5_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨3156848639,5662310400,by decide,by decide⟩ : ℚ) (⟨394619903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_5_1v (by simp) n1118_5_1t10
private theorem n1118_4_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨394619903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_5_0j10 n1118_5_1j10
private theorem n1118_4_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨394619903,707788800,by decide,by decide⟩ : ℚ) (⟨49330943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_4_1v (by simp) n1118_4_1t10
private theorem n1118_3_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨49330943,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_4_0j10 n1118_4_1j10
private theorem n1118_3_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨49330943,88473600,by decide,by decide⟩ : ℚ) (⟨6167231,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_3_1v (by simp) n1118_3_1t10
private theorem n1118_2_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨6167231,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_3_0j10 n1118_3_1j10
private theorem n1118_2_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨6167231,11059200,by decide,by decide⟩ : ℚ) (⟨771119,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_2_1v (by simp) n1118_2_1t10
private theorem n1118_1_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨771119,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_2_0j10 n1118_2_1j10
private theorem n1118_1_1j5 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨771119,1382400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_1_1v (by simp) n1118_1_1t5
private theorem n1118_2_2j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨771119,1382400,by decide,by decide⟩ : ℚ) (⟨228543,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_2_2v (by simp) n1118_2_2t10
private theorem n1118_3_6j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨228543,409600,by decide,by decide⟩ : ℚ) (⟨49372073,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_3_6v (by simp) n1118_3_6t10
private theorem n1118_4_14j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨49372073,88473600,by decide,by decide⟩ : ℚ) (⟨14629763,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_4_14v (by simp) n1118_4_14t10
private theorem n1118_5_30j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨14629763,26214400,by decide,by decide⟩ : ℚ) (⟨3160136609,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_5_30v (by simp) n1118_5_30t10
private theorem n1118_6_62j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨3160136609,5662310400,by decide,by decide⟩ : ℚ) (⟨936352723,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_6_62v (by simp) n1118_6_62t10
private theorem n1118_6_63j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨936352723,1677721600,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1118_6_63v (by simp) n1118_6_63t10
private theorem n1118_5_31j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨3160136609,5662310400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_6_62j10 n1118_6_63j10
private theorem n1118_4_15j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨14629763,26214400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_5_30j10 n1118_5_31j10
private theorem n1118_3_7j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨49372073,88473600,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_4_14j10 n1118_4_15j10
private theorem n1118_2_3j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨228543,409600,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_3_6j10 n1118_3_7j10
private theorem n1118_1_1j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨771119,1382400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_2_2j10 n1118_2_3j10
private theorem n1118_0_0j5 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1118_1_0j5 n1118_1_1j5
private theorem n1118_0_0j10 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1118_1_0j10 n1118_1_1j10
private theorem n1118_0_0j4 : SpanFeatureComponent (atomOwner ⟨1118,by decide⟩) 111 (⟨223,400,by decide,by decide⟩ : ℚ) (⟨96443,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1118_valid endpointValue1119_valid endpointPass1118_4
theorem atomReplay1118 : Numerics.SpanFeatureBounds (atomOwner ⟨1118,by decide⟩) (atomSpan ⟨1118,by decide⟩) (atomLeft ⟨1118,by decide⟩) (atomRight ⟨1118,by decide⟩) := by
  have hs : atomSpan ⟨1118,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1118,by decide⟩ = (⟨223,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1118,by decide⟩ = (⟨96443,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1118_0_0j0
  · exact n1118_0_0j1
  · exact n1118_0_0j2
  · exact n1118_0_0j3
  · exact n1118_0_0j4
  · exact n1118_0_0j5
  · exact n1118_0_0j6
  · exact n1118_0_0j7
  · exact n1118_0_0j8
  · exact n1118_0_0j9
  · exact n1118_0_0j10
private theorem n1119_0_0j0 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t0
private theorem n1119_0_0j1 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t1
private theorem n1119_0_0j2 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t2
private theorem n1119_0_0j3 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t3
private theorem n1119_0_0j6 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes111) n1119_0_0v (fun _ => activeSpan111) n1119_0_0t6
private theorem n1119_0_0j7 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t7
private theorem n1119_0_0j8 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t8
private theorem n1119_0_0j9 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_0_0v (by simp) n1119_0_0t9
private theorem n1119_1_0j5 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨28591,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_1_0v (by simp) n1119_1_0t5
private theorem n1119_6_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨25282383679,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_6_0v (by simp) n1119_6_0t10
private theorem n1119_6_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨25282383679,45298483200,by decide,by decide⟩ : ℚ) (⟨117050061,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_6_1v (by simp) n1119_6_1t10
private theorem n1119_5_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨117050061,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_6_0j10 n1119_6_1j10
private theorem n1119_5_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨117050061,209715200,by decide,by decide⟩ : ℚ) (⟨395057359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_5_1v (by simp) n1119_5_1t10
private theorem n1119_4_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨395057359,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_5_0j10 n1119_5_1j10
private theorem n1119_4_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨395057359,707788800,by decide,by decide⟩ : ℚ) (⟨1829093,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_4_1v (by simp) n1119_4_1t10
private theorem n1119_3_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨1829093,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_4_0j10 n1119_4_1j10
private theorem n1119_3_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨1829093,3276800,by decide,by decide⟩ : ℚ) (⟨6174019,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_3_1v (by simp) n1119_3_1t10
private theorem n1119_2_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨6174019,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_3_0j10 n1119_3_1j10
private theorem n1119_2_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨6174019,11059200,by decide,by decide⟩ : ℚ) (⟨28591,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_2_1v (by simp) n1119_2_1t10
private theorem n1119_1_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨28591,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_2_0j10 n1119_2_1j10
private theorem n1119_1_1j5 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨28591,51200,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_1_1v (by simp) n1119_1_1t5
private theorem n1119_2_2j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨28591,51200,by decide,by decide⟩ : ℚ) (⟨6177257,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_2_2v (by simp) n1119_2_2t10
private theorem n1119_3_6j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨6177257,11059200,by decide,by decide⟩ : ℚ) (⟨1830531,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_3_6v (by simp) n1119_3_6t10
private theorem n1119_4_14j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨1830531,3276800,by decide,by decide⟩ : ℚ) (⟨395419553,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_4_14v (by simp) n1119_4_14t10
private theorem n1119_5_30j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨395419553,707788800,by decide,by decide⟩ : ℚ) (⟨117165011,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_5_30v (by simp) n1119_5_30t10
private theorem n1119_6_62j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨117165011,209715200,by decide,by decide⟩ : ℚ) (⟨25308036737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_6_62v (by simp) n1119_6_62t10
private theorem n1119_6_63j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨25308036737,45298483200,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1119_6_63v (by simp) n1119_6_63t10
private theorem n1119_5_31j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨117165011,209715200,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_6_62j10 n1119_6_63j10
private theorem n1119_4_15j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨395419553,707788800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_5_30j10 n1119_5_31j10
private theorem n1119_3_7j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨1830531,3276800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_4_14j10 n1119_4_15j10
private theorem n1119_2_3j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨6177257,11059200,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_3_6j10 n1119_3_7j10
private theorem n1119_1_1j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨28591,51200,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_2_2j10 n1119_2_3j10
private theorem n1119_0_0j5 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  spanFeatureComponent_join n1119_1_0j5 n1119_1_1j5
private theorem n1119_0_0j10 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ :=
  spanFeatureComponent_join n1119_1_0j10 n1119_1_1j10
private theorem n1119_0_0j4 : SpanFeatureComponent (atomOwner ⟨1119,by decide⟩) 111 (⟨96443,172800,by decide,by decide⟩ : ℚ) (⟨3017,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion118.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1119_valid endpointValue1120_valid endpointPass1119_4
theorem atomReplay1119 : Numerics.SpanFeatureBounds (atomOwner ⟨1119,by decide⟩) (atomSpan ⟨1119,by decide⟩) (atomLeft ⟨1119,by decide⟩) (atomRight ⟨1119,by decide⟩) := by
  have hs : atomSpan ⟨1119,by decide⟩ = 111 := by decide +kernel
  have hl : atomLeft ⟨1119,by decide⟩ = (⟨96443,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1119,by decide⟩ = (⟨3017,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1119_0_0j0
  · exact n1119_0_0j1
  · exact n1119_0_0j2
  · exact n1119_0_0j3
  · exact n1119_0_0j4
  · exact n1119_0_0j5
  · exact n1119_0_0j6
  · exact n1119_0_0j7
  · exact n1119_0_0j8
  · exact n1119_0_0j9
  · exact n1119_0_0j10

theorem replayPart34 : CoversIndices AtomReplayed 1088 1120 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1088 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1088
  · intro h
    exact atomReplay1089
  · intro h
    exact atomReplay1090
  · intro h
    exact atomReplay1091
  · intro h
    exact atomReplay1092
  · intro h
    exact atomReplay1093
  · intro h
    exact atomReplay1094
  · intro h
    exact atomReplay1095
  · intro h
    exact atomReplay1096
  · intro h
    exact atomReplay1097
  · intro h
    exact atomReplay1098
  · intro h
    exact atomReplay1099
  · intro h
    exact atomReplay1100
  · intro h
    exact atomReplay1101
  · intro h
    exact atomReplay1102
  · intro h
    exact atomReplay1103
  · intro h
    exact atomReplay1104
  · intro h
    exact atomReplay1105
  · intro h
    exact atomReplay1106
  · intro h
    exact atomReplay1107
  · intro h
    exact atomReplay1108
  · intro h
    exact atomReplay1109
  · intro h
    exact atomReplay1110
  · intro h
    exact atomReplay1111
  · intro h
    exact atomReplay1112
  · intro h
    exact atomReplay1113
  · intro h
    exact atomReplay1114
  · intro h
    exact atomReplay1115
  · intro h
    exact atomReplay1116
  · intro h
    exact atomReplay1117
  · intro h
    exact atomReplay1118
  · intro h
    exact atomReplay1119
end Frankl.CertificateFeature
